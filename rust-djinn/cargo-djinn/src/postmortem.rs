//! Post-mortems of `optimize` rounds: after every round a model reads the
//! diff, the agent's final message, its ANALYSIS.md, the measurement report
//! and the transcript tail, and writes a structured record. The records are
//! the history later rounds see (not the agent's own summary).

use serde::{Deserialize, Serialize};
use std::fs;
use std::path::Path;

#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct PostMortem {
    #[serde(default)]
    pub title: String,
    #[serde(default)]
    pub one_liner: String,
    #[serde(default)]
    pub idea: String,
    #[serde(default)]
    pub attempted: String,
    #[serde(default)]
    pub worked: String,
    #[serde(default)]
    pub failed: String,
    #[serde(default)]
    pub learned: String,
    /// confirmed | refuted | inconclusive
    #[serde(default)]
    pub verdict: String,
}

/// What the post-mortem writer gets to see.
pub struct Input<'a> {
    pub cycle: usize,
    /// `Aeneas` or `Verus`
    pub backend: &'a str,
    pub agent: &'a str,
    pub verdict: &'a str,
    pub accepted: bool,
    pub report: Option<&'a str>,
    pub diff: &'a str,
    pub final_message: &'a str,
    pub analysis: Option<&'a str>,
    pub transcript: &'a str,
    pub suggested_idea: Option<&'a str>,
}

fn clip(s: &str, max: usize) -> String {
    if s.len() <= max {
        return s.to_string();
    }
    let mut end = max;
    while !s.is_char_boundary(end) {
        end -= 1;
    }
    format!("{}\n[... {} bytes cut ...]", &s[..end], s.len() - end)
}

fn clip_head_tail(s: &str, max: usize) -> String {
    if s.len() <= max {
        return s.to_string();
    }
    let half = max / 2;
    let mut a = half;
    while !s.is_char_boundary(a) {
        a -= 1;
    }
    let mut b = s.len() - half;
    while !s.is_char_boundary(b) {
        b += 1;
    }
    format!("{}\n[... {} bytes cut ...]\n{}", &s[..a], b - a, &s[b..])
}

pub fn prompt(i: &Input) -> String {
    let mut p = format!(
        "You write the POST-MORTEM of one optimisation round of a verified Rust crate (Djinn on {backend}: \
the agent edits the solution and its proofs; a round is kept only if the proofs verify and the \
harness measures the code faster beyond noise). Treat the material below as evidence; report what was \
measured, not what was claimed. The record you write is shown to every later round, so make it \
specific: name the technique, the numbers, and what the next attempt should and should not do.\n\n\
## Round {cycle} by {agent}\n\nHarness verdict: {verdict} ({acc})\n",
        cycle = i.cycle,
        backend = i.backend,
        agent = i.agent,
        verdict = i.verdict,
        acc = if i.accepted { "ACCEPTED: this is the new HEAD" } else { "not accepted: reverted" },
    );
    if let Some(idea) = i.suggested_idea {
        p.push_str(&format!("\nThe round was given this suggested direction by the ideator (say whether it was followed):\n{}\n", clip(idea, 2000)));
    }
    if let Some(r) = i.report {
        p.push_str(&format!("\n## The harness's measurement of the round's result (candidate / HEAD per point; lower is faster)\n\n```\n{}\n```\n", clip(r, 12_000)));
    }
    p.push_str(&format!("\n## The agent's final message\n\n{}\n", clip(i.final_message, 6000)));
    if let Some(a) = i.analysis {
        p.push_str(&format!("\n## The agent's ANALYSIS.md (its own hand-over)\n\n{}\n", clip(a, 12_000)));
    }
    p.push_str(&format!("\n## Diff of the solution and proofs (HEAD -> the round's result)\n\n```diff\n{}\n```\n", clip_head_tail(i.diff, 60_000)));
    p.push_str(&format!("\n## Transcript tail (assistant text and tool calls)\n\n```\n{}\n```\n", clip_head_tail(i.transcript, 40_000)));
    p.push_str(
        "\n## Your answer\n\nReply with ONE JSON object and nothing else (no prose before or after, no code fence):\n\
{\"title\": \"<= 12 words naming the technique and its effect\",\n \"one_liner\": \"one sentence: what was done and what the harness measured\",\n \
\"idea\": \"the idea the round pursued\",\n \"attempted\": \"what was actually implemented and measured, with the numbers the agent saw\",\n \
\"worked\": \"what produced a measured gain (or 'nothing')\",\n \"failed\": \"what was tried and dropped, what regressed, what did not verify; name the sub-variants\",\n \
\"learned\": \"the transferable lesson for the next round: what to keep, what not to repeat, where the remaining time goes\",\n \
\"verdict\": \"confirmed|refuted|inconclusive\"}\n\
`confirmed` = the idea produced the measured gain the harness accepted; `refuted` = it was properly tried and the measurement says no; \
`inconclusive` = it was not really tested (did not verify, ran out of time, noise).\n",
    );
    p
}

/// The first JSON object in a model's answer (fences and prose around it tolerated).
pub fn extract_json(text: &str) -> Option<serde_json::Value> {
    let bytes = text.as_bytes();
    let mut start = None;
    for (idx, &b) in bytes.iter().enumerate() {
        if b == b'{' {
            start = Some(idx);
            break;
        }
    }
    let start = start?;
    // walk to the matching brace, skipping strings
    let mut depth = 0i32;
    let mut in_str = false;
    let mut esc = false;
    for (idx, &b) in bytes.iter().enumerate().skip(start) {
        if in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    if let Ok(v) = serde_json::from_str::<serde_json::Value>(&text[start..=idx]) {
                        return Some(v);
                    }
                    break;
                }
            }
            _ => {}
        }
    }
    // a truncated or sloppy answer: try up to the last brace
    let end = text.rfind('}')?;
    serde_json::from_str(&text[start..=end]).ok()
}

/// The first JSON array in a model's answer.
pub fn extract_json_array(text: &str) -> Option<Vec<serde_json::Value>> {
    let start = text.find('[')?;
    let bytes = text.as_bytes();
    let mut depth = 0i32;
    let mut in_str = false;
    let mut esc = false;
    for (idx, &b) in bytes.iter().enumerate().skip(start) {
        if in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'[' => depth += 1,
            b']' => {
                depth -= 1;
                if depth == 0 {
                    if let Ok(serde_json::Value::Array(a)) = serde_json::from_str::<serde_json::Value>(&text[start..=idx]) {
                        return Some(a);
                    }
                    break;
                }
            }
            _ => {}
        }
    }
    let end = text.rfind(']')?;
    match serde_json::from_str::<serde_json::Value>(&text[start..=end]) {
        Ok(serde_json::Value::Array(a)) => Some(a),
        _ => None,
    }
}

fn field(v: &serde_json::Value, k: &str) -> String {
    match &v[k] {
        serde_json::Value::String(s) => s.trim().to_string(),
        serde_json::Value::Null => String::new(),
        other => other.to_string(),
    }
}

pub fn parse(text: &str) -> Option<PostMortem> {
    let v = extract_json(text)?;
    let mut pm = PostMortem {
        title: field(&v, "title"),
        one_liner: field(&v, "one_liner"),
        idea: field(&v, "idea"),
        attempted: field(&v, "attempted"),
        worked: field(&v, "worked"),
        failed: field(&v, "failed"),
        learned: field(&v, "learned"),
        verdict: field(&v, "verdict").to_lowercase(),
    };
    if !["confirmed", "refuted", "inconclusive"].contains(&pm.verdict.as_str()) {
        pm.verdict = "inconclusive".into();
    }
    if pm.title.is_empty() && pm.one_liner.is_empty() {
        return None;
    }
    if pm.title.is_empty() {
        pm.title = pm.one_liner.chars().take(80).collect();
    }
    Some(pm)
}

/// A record built from the agent's final message when the writer failed.
pub fn fallback(final_message: &str, accepted: bool) -> PostMortem {
    let one: String = final_message.lines().collect::<Vec<_>>().join(" ");
    PostMortem {
        title: one.chars().take(80).collect(),
        one_liner: one.chars().take(300).collect(),
        attempted: final_message.chars().take(1200).collect(),
        verdict: if accepted { "confirmed".into() } else { "inconclusive".into() },
        ..Default::default()
    }
}

/// Assistant text and tool calls of an agent log (Claude stream-json, Codex
/// JSONL or agy stream-json), newest last, at most `max_chars` (the tail).
pub fn transcript_digest(log: &Path, max_chars: usize) -> String {
    let Ok(text) = fs::read_to_string(log) else { return String::new() };
    let mut out: Vec<String> = Vec::new();
    // agy: a response is the `text_delta` fragments of one step
    let mut agy_text: (Option<u64>, String) = (None, String::new());
    for line in text.lines() {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else { continue };
        if v["event"] == "step_update" {
            let s = &v["step_update"];
            let done = s["state"] != "ACTIVE";
            match s["step_type"].as_str().unwrap_or("") {
                "agent_response" => {
                    if agy_text.0 != s["step_index"].as_u64() {
                        agy_text = (s["step_index"].as_u64(), String::new());
                    }
                    agy_text.1.push_str(s["text_delta"].as_str().unwrap_or(""));
                    if done && !agy_text.1.trim().is_empty() {
                        out.push(format!("A: {}", agy_text.1.trim()));
                    }
                }
                "tool" if done => {
                    let p = &s["tool_info"]["parameters"];
                    let name = s["tool_name"].as_str().unwrap_or("?");
                    let arg = match (p["ServerName"].as_str(), p["ToolName"].as_str()) {
                        (Some(srv), Some(t)) => format!("{srv}/{t}"),
                        _ => ["CommandLine", "AbsolutePath", "TargetFile", "Path", "SearchPath", "Query", "Pattern"].iter().find_map(|k| p[*k].as_str()).unwrap_or("").to_string(),
                    };
                    let arg: String = arg.lines().next().unwrap_or("").chars().take(160).collect();
                    out.push(format!("T: {name} {arg}"));
                }
                _ => {}
            }
            continue;
        }
        if v["type"] == "assistant" {
            for c in v["message"]["content"].as_array().into_iter().flatten() {
                if c["type"] == "text" {
                    if let Some(t) = c["text"].as_str() {
                        out.push(format!("A: {}", t.trim()));
                    }
                } else if c["type"] == "tool_use" {
                    let name = c["name"].as_str().unwrap_or("?");
                    let arg = c["input"]["command"].as_str().or_else(|| c["input"]["file_path"].as_str()).or_else(|| c["input"]["pattern"].as_str()).unwrap_or("");
                    let arg: String = arg.lines().next().unwrap_or("").chars().take(160).collect();
                    out.push(format!("T: {name} {arg}"));
                }
            }
        } else if v["type"] == "item.completed" {
            let it = &v["item"];
            match it["type"].as_str().unwrap_or("") {
                "agent_message" => {
                    if let Some(t) = it["text"].as_str() {
                        out.push(format!("A: {}", t.trim()));
                    }
                }
                "command_execution" => {
                    let cmd: String = it["command"].as_str().unwrap_or("").lines().next().unwrap_or("").chars().take(160).collect();
                    out.push(format!("T: bash {cmd}"));
                }
                "mcp_tool_call" => out.push(format!("T: {}", it["tool"].as_str().or_else(|| it["name"].as_str()).unwrap_or("mcp"))),
                "reasoning" => {}
                _ => {}
            }
        }
    }
    let joined = out.join("\n");
    if joined.len() <= max_chars {
        return joined;
    }
    let mut cut = joined.len() - max_chars;
    while !joined.is_char_boundary(cut) {
        cut += 1;
    }
    format!("[... earlier transcript cut ...]\n{}", &joined[cut..])
}

/// Run the writer through `ask` (the prompt in, the model's text out): the
/// caller supplies the account handling and retries.
pub fn write_with(input: &Input, ask: &mut dyn FnMut(&str) -> Result<String, String>) -> Result<PostMortem, String> {
    let text = ask(&prompt(input))?;
    parse(&text).ok_or_else(|| format!("no JSON record in the post-mortem answer: {}", text.chars().take(300).collect::<String>()))
}

/// A unified diff between two trees, for each (old, new) pair of files or
/// directories that exist on both sides.
pub fn tree_diff(pairs: &[(&Path, &Path)]) -> String {
    let mut s = String::new();
    let run = |a: &Path, b: &Path| -> String {
        std::process::Command::new("diff")
            .args(["-ru", "--label", &a.to_string_lossy(), "--label", &b.to_string_lossy()])
            .arg(a)
            .arg(b)
            .output()
            .map(|o| String::from_utf8_lossy(&o.stdout).into_owned())
            .unwrap_or_default()
    };
    for (a, b) in pairs {
        if a.exists() && b.exists() {
            s.push_str(&run(a, b));
        }
    }
    if s.trim().is_empty() {
        s.push_str("(no change)");
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn agy_transcripts_are_digested() {
        let dir = std::env::temp_dir().join(format!("djinn-pm-agy-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let log = dir.join("agent.log");
        std::fs::write(&log, r#"{"event":"init","conversation_id":"c","init":{}}
{"event":"step_update","step_update":{"step_index":1,"state":"ACTIVE","step_type":"agent_response","text_delta":"Let me "}}
{"event":"step_update","step_update":{"step_index":1,"state":"DONE","step_type":"agent_response","text_delta":"verify."}}
{"event":"step_update","step_update":{"step_index":2,"state":"ACTIVE","step_type":"tool","tool_name":"call_mcp_tool","tool_info":{"parameters":{"ServerName":"djinn","ToolName":"verify"}}}}
{"event":"step_update","step_update":{"step_index":2,"state":"DONE","step_type":"tool","tool_name":"call_mcp_tool","tool_info":{"parameters":{"ServerName":"djinn","ToolName":"verify"},"output":"PASS"}}}
{"event":"step_update","step_update":{"step_index":3,"state":"ERROR","step_type":"tool","tool_name":"run_command","tool_info":{"parameters":{"CommandLine":"./bench --points 1\nmore"}}}}
"#).unwrap();
        assert_eq!(transcript_digest(&log, 10_000), "A: Let me verify.\nT: call_mcp_tool djinn/verify\nT: run_command ./bench --points 1");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn extracts_json_with_prose_and_fences() {
        let t = "Here is the record:\n```json\n{\"title\": \"Packed table\", \"one_liner\": \"did x {braces} inside\", \"verdict\": \"CONFIRMED\", \"learned\": \"a \\\"quoted\\\" lesson\"}\n```\nthanks";
        let pm = parse(t).unwrap();
        assert_eq!(pm.title, "Packed table");
        assert_eq!(pm.verdict, "confirmed");
        assert_eq!(pm.learned, "a \"quoted\" lesson");
        assert!(parse("no json here").is_none());
        let bad = parse("{\"title\": \"x\", \"verdict\": \"maybe\"}").unwrap();
        assert_eq!(bad.verdict, "inconclusive");
        let arr = extract_json_array("ideas: [{\"title\": \"a\"}, {\"title\": \"b\"}] done").unwrap();
        assert_eq!(arr.len(), 2);
    }

    #[test]
    fn prompt_has_sections() {
        let i = Input { cycle: 3, backend: "Verus", agent: "claude", verdict: "accepted (2.1% better)", accepted: true, report: Some("mean ratio 0.979"), diff: "--- a\n+++ b\n", final_message: "I did X", analysis: None, transcript: "A: hi\nT: Bash ./bench", suggested_idea: Some("try Y") };
        let p = prompt(&i);
        for s in ["Djinn on Verus", "## Round 3 by claude", "ACCEPTED", "suggested direction", "## The harness's measurement", "## Diff", "## Transcript tail", "\"verdict\": \"confirmed|refuted|inconclusive\""] {
            assert!(p.contains(s), "missing {s}");
        }
    }
}
