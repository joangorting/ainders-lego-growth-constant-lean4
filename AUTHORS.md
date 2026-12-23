# Authors & Contributors

## Research Lead & Publisher

- **Anders Houlberg** — Research Lead / Primary Author ([ainders.dk](https://ainders.dk), ORCID: `0009-0001-5943-3957`)
- **Ainders Math Lab** — Publisher ([https://ainders.dk](https://ainders.dk), Copenhagen, Denmark)

## AI Research & Verification Workflow

- **Mathematical Design, Certificate Synthesis & Lean 4 Proof Engineering:** AI-assisted research workflow (`Google Gemini`, `Anthropic Claude`) directed by Anders Houlberg.
- **Zero-Prior-Context Blind Hostile Audits:** `Claude Opus 5.6` (fresh-session reviews) and `GPT-6.3-Astra` (`xhigh`, independent cross-family audit).
- **Mechanical Verification:** All seven exported theorems are mechanically verified by three independent type-checking kernels — the Lean `v4.36.0` kernel (via `lake --wfail build`, `leanchecker --fresh`, and `lake comparator`), the independent Rust kernel `nanoda`, and the independent Rust kernel `con-ron` (`--verified`) — under standard Lean axioms `[propext, Classical.choice, Quot.sound]` only.
