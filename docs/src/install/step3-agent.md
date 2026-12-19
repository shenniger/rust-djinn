# Step 3: Set up a coding agent

`cargo djinn implement` and `cargo djinn optimize` hand your specification to
a coding agent. Everything else (checking, verifying, benchmarking) runs
locally and costs nothing. djinn works with three agents; install at least
one:

| Agent | Models | Install | Log in |
|---|---|---|---|
| [Claude Code](https://docs.anthropic.com/en/docs/claude-code) | Claude | `npm install -g @anthropic-ai/claude-code` or `brew install --cask claude-code` | run `claude` once |
| [Codex CLI](https://github.com/openai/codex) | GPT | `npm install -g @openai/codex` or `brew install codex` | run `codex` once |
| [Antigravity CLI](https://antigravity.google/docs/install) | Gemini, Claude | the installer on its website | `agy login` |

Usage counts against your Claude, ChatGPT or Google subscription. (With
Claude Code or Codex, you can instead set `ANTHROPIC_API_KEY` or
`OPENAI_API_KEY` and pay per token.)

Check that your agent answers:

```sh
claude -p 'say ok'      # Claude Code
codex exec 'say ok'     # Codex
agy -p 'say ok'         # Antigravity
```

djinn uses Codex unless you say otherwise. Pick the agent per run with
`--agent claude`, `--agent codex` or `--agent agy`.

> [!TIP]
> Coding agents are not cheap, and proofs take many attempts. If you're not
> on one of the bigger subscriptions, djinn will noticeably eat into your
> usage. Pass `--limit 5` to `implement` and `optimize` to stop a run once
> its estimated cost reaches five dollars. (Antigravity reports tokens rather
> than dollars, so for it `--limit` only works if you tell djinn its prices
> in `[package.metadata.djinn.prices]`.)

## Optional: help with writing specifications

The agent above writes the *code*. If you'd also like an assistant that
helps you write *specifications*, djinn comes with a skill for Claude Code:
`skills/djinn-specs` in the checkout. It knows the language's exact rules and
common pitfalls, runs the smoke-test for you and fixes what it finds, and
never starts a paid `implement` or `optimize` run without asking.

To install it for all your projects:

```sh
# in the checkout:
mkdir -p ~/.claude/skills
ln -s "$PWD/skills/djinn-specs" ~/.claude/skills/djinn-specs
```

Claude Code then uses it whenever you work on a `djinn!` block. (Other
agents can read `skills/djinn-specs/SKILL.md` directly.)

Next: [step 4](step4-editor.md), setting up your editor.
