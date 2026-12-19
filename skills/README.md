# Agent skills

- [`djinn-specs`](djinn-specs/SKILL.md): helps you write, check and repair
  djinn specifications. It knows the language's exact rules and pitfalls, a
  set of tested patterns, and the smoke-test loop. It never writes the
  implementation or starts a paid `implement` or `optimize` run on its own.

To use it with Claude Code, copy (or link) the skill directory into your
project's `.claude/skills/`, or into `~/.claude/skills/` to have it in every
project:

```sh
ln -s /path/to/rust-djinn/skills/djinn-specs ~/.claude/skills/djinn-specs
```

Other agents can read `djinn-specs/SKILL.md` directly; it links to its
reference files.

`references/language.md` is generated from the book's language reference:
after changing `docs/src/reference.md`, run `scripts/sync-skill.sh`.
