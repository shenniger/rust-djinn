//! The ideator of `optimize`: every K rounds, or after M rounds without
//! progress, a model reads the solution, the post-mortems and the latest
//! measurement and banks ideas with evidence. The next rounds get one banked
//! idea each as a suggested direction.

use crate::postmortem::{self, PostMortem};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::Path;

#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct Idea {
    pub id: usize,
    #[serde(default)]
    pub cycle_created: usize,
    #[serde(default)]
    pub title: String,
    #[serde(default)]
    pub idea: String,
    #[serde(default)]
    pub evidence: String,
    #[serde(default)]
    pub expected_gain: String,
    /// banked | suggested | tried | refuted | confirmed
    #[serde(default)]
    pub status: String,
    /// the cycle that got it as a suggestion
    #[serde(default)]
    pub suggested_cycle: Option<usize>,
}

impl Idea {
    pub fn text_for_prompt(&self) -> String {
        format!("**{}** (idea #{})\n{}\nEvidence: {}\nExpected gain: {}", self.title, self.id, self.idea, self.evidence, self.expected_gain)
    }
}

/// Whether the ideator fires before cycle `cycle` (1-based): every `every`
/// cycles, or when the last `after_stalls` rounds were all not accepted and
/// it did not already fire for that reason on the previous cycle.
/// `accepted` lists the rounds so far, oldest first.
pub fn should_fire(cycle: usize, every: usize, after_stalls: usize, accepted: &[bool], last_fired: Option<usize>) -> Option<&'static str> {
    if every == 0 && after_stalls == 0 {
        return None;
    }
    if every > 0 && cycle > 0 && cycle % every == 0 {
        return Some("every");
    }
    if after_stalls > 0 && accepted.len() >= after_stalls && accepted[accepted.len() - after_stalls..].iter().all(|a| !a) && last_fired != Some(cycle - 1) {
        return Some("stalls");
    }
    None
}

pub struct Input<'a> {
    /// `Aeneas` or `Verus`
    pub backend: &'a str,
    pub goal: &'a str,
    pub solution: &'a str,
    pub proofs_summary: &'a str,
    pub report: Option<&'a str>,
    pub postmortems: &'a [(usize, PostMortem)],
    pub banked: &'a [Idea],
    pub n_ideas: usize,
    /// the tool-turn budget of the call (stated in the prompt)
    pub max_turns: usize,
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

pub fn prompt(i: &Input) -> String {
    let mut p = format!(
        "You are the IDEATOR of a performance hill-climb on a verified Rust crate (Djinn on {backend}). Coding agents \
run one round at a time: they edit the solution and its proofs, and a round is kept only if the proofs \
verify and the harness measures the code faster beyond noise. Your job is NOT to write code: it is to propose \
the next directions worth a round, each grounded in evidence from the material below (a measurement, a \
post-mortem, a property of the code you can point to). An idea without evidence is discarded.\n\n\
The current solution (`solution/`) and proofs (`proofs/`) are in the working directory, and the solution is \
also quoted below. Your budget is {turns} tool turns in total; spend at most half of them reading, then \
answer. Running out of turns without the JSON answer wastes the round.\n\n\
## The goal\n\n{}\n",
        i.goal,
        backend = i.backend,
        turns = i.max_turns
    );
    if let Some(r) = i.report {
        p.push_str(&format!("\n## The latest measurement (per point)\n\n```\n{}\n```\n", clip(r, 12_000)));
    }
    p.push_str("\n## Post-mortems of the rounds so far (oldest first)\n\n");
    if i.postmortems.is_empty() {
        p.push_str("(none yet)\n");
    }
    for (cycle, pm) in i.postmortems {
        p.push_str(&format!("- round {cycle} [{}] **{}** — {}\n  learned: {}\n  failed: {}\n", pm.verdict, pm.title, pm.one_liner, clip(&pm.learned, 600), clip(&pm.failed, 400)));
    }
    p.push_str("\n## Ideas already banked (do not repeat them; refine or replace)\n\n");
    if i.banked.is_empty() {
        p.push_str("(none)\n");
    }
    for b in i.banked {
        p.push_str(&format!("- #{} [{}] {}: {}\n", b.id, b.status, b.title, clip(&b.idea, 300)));
    }
    p.push_str(&format!("\n## The current solution\n\n```rust\n{}\n```\n", clip(i.solution, 120_000)));
    if !i.proofs_summary.is_empty() {
        p.push_str(&format!("\n## The proofs (summary)\n\n{}\n", clip(i.proofs_summary, 8000)));
    }
    p.push_str(&format!(
        "\n## Your answer\n\nReply with ONE JSON array of {} objects and nothing else (no prose, no code fence):\n\
[{{\"title\": \"<= 10 words\", \"idea\": \"what to change, concretely enough that an agent can start; which functions; what the proof will need\", \
\"evidence\": \"the measurement, post-mortem line or code property this rests on (quote it)\", \"expected_gain\": \"a rough number with its reasoning\"}}, ...]\n\
Prefer ideas that address where the time goes now, that no earlier round has refuted, and that a single round can implement and prove. \
Vary them: not four variants of one trick.\n",
        i.n_ideas
    ));
    p
}

pub fn parse(text: &str, next_id: usize, cycle: usize) -> Vec<Idea> {
    let Some(arr) = postmortem::extract_json_array(text) else { return Vec::new() };
    let field = |v: &serde_json::Value, k: &str| -> String {
        match &v[k] {
            serde_json::Value::String(s) => s.trim().to_string(),
            serde_json::Value::Null => String::new(),
            other => other.to_string(),
        }
    };
    let mut out = Vec::new();
    for v in arr {
        let idea = Idea {
            id: next_id + out.len(),
            cycle_created: cycle,
            title: field(&v, "title"),
            idea: field(&v, "idea"),
            evidence: field(&v, "evidence"),
            expected_gain: field(&v, "expected_gain"),
            status: "banked".into(),
            suggested_cycle: None,
        };
        if idea.evidence.is_empty() || idea.idea.is_empty() {
            continue; // no evidence, no idea
        }
        out.push(idea);
    }
    out
}

/// A short summary of the main proof file: its size and lemma names.
pub fn proofs_summary(proofs: &Path) -> String {
    let Ok(t) = fs::read_to_string(proofs) else { return String::new() };
    let names: Vec<&str> = t
        .lines()
        .filter_map(|l| {
            let l = l.trim().trim_start_matches("pub ");
            l.strip_prefix("theorem ").or_else(|| l.strip_prefix("proof fn "))
        })
        .filter_map(|r| r.split(|c: char| c.is_whitespace() || c == '(' || c == '<').next())
        .collect();
    format!("{} lines, {} lemmas: {}", t.lines().count(), names.len(), names.iter().take(60).cloned().collect::<Vec<_>>().join(", "))
}

/// Run the ideator through `ask` (the prompt in, the model's text out).
pub fn run_with(input: &Input, next_id: usize, cycle: usize, ask: &mut dyn FnMut(&str) -> Result<String, String>) -> Result<Vec<Idea>, String> {
    let text = ask(&prompt(input))?;
    let ideas = parse(&text, next_id, cycle);
    if ideas.is_empty() {
        return Err(format!("the ideator returned no usable idea: {}", text.chars().take(300).collect::<String>()));
    }
    Ok(ideas)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cadence() {
        // every 5, or after 2 stalls
        assert_eq!(should_fire(1, 5, 2, &[], None), None);
        assert_eq!(should_fire(5, 5, 2, &[true, true, true, true], None), Some("every"));
        assert_eq!(should_fire(3, 5, 2, &[false, false], None), Some("stalls"));
        assert_eq!(should_fire(4, 5, 2, &[false, false, false], Some(3)), None, "fired at 3 for stalls: not again at 4");
        assert_eq!(should_fire(5, 5, 2, &[false, false, false, false], Some(3)), Some("every"));
        assert_eq!(should_fire(6, 5, 2, &[false, false, false, false, false], Some(5)), None);
        assert_eq!(should_fire(7, 5, 2, &[false; 6], Some(5)), Some("stalls"));
        assert_eq!(should_fire(3, 5, 2, &[true, false], None), None);
        assert_eq!(should_fire(10, 0, 0, &[false; 9], None), None, "disabled");
        assert_eq!(should_fire(10, 0, 2, &[false; 9], None), Some("stalls"));
    }

    #[test]
    fn prompt_states_the_turn_budget() {
        let i = Input { backend: "Verus", goal: "faster", solution: "fn x() {}", proofs_summary: "", report: None, postmortems: &[], banked: &[], n_ideas: 4, max_turns: 40 };
        let p = prompt(&i);
        assert!(p.contains("Your budget is 40 tool turns in total; spend at most half of them reading"));
        assert!(p.contains("Djinn on Verus") && p.contains("proofs (`proofs/`) are in the working directory"));
    }

    #[test]
    fn parse_drops_ideas_without_evidence() {
        let t = "[{\"title\": \"A\", \"idea\": \"do a\", \"evidence\": \"nci is 30% of the time\", \"expected_gain\": \"3%\"}, {\"title\": \"B\", \"idea\": \"do b\", \"evidence\": \"\"}]";
        let v = parse(t, 7, 4);
        assert_eq!(v.len(), 1);
        assert_eq!(v[0].id, 7);
        assert_eq!(v[0].status, "banked");
        assert_eq!(v[0].cycle_created, 4);
    }
}
