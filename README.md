# Classical Waring in Lean via Bombieri–Lang

Lean formalization for the December 2026 preprint *Bombieri–Lang, Hypothesis K\*, and Waring's Problem* by M. Davidson and T. D. Wooley. This repository contains the reconstructed December 15, 2026 source checkpoint.

`src/Waring.lean` applies the uniform exceptional-cover clause of `w823025.w765667` from the Alpöge–Anonymous–Claude proof. The main Lean statements cover the cubic sixth-moment bound, Hypothesis K\* for every degree at least three, the classical bounds for `G(k)`, `G(8) = 32`, and the representation of all sufficiently large integers by exactly 32 positive eighth powers. [Upstream verification report](https://math.mit.edu/~drew/alpoge-anon-claude/project-04/index.html#UniformBombieriLangProved)

The proof uses Google DeepMind’s PaperLib and the Lean repositories OpenAI and Anthropic released on December 12, 2026.

## Verification status

The December 15 checkpoint records separate checks of the upstream proof and the Waring support modules, including a test of the statement match with an explicit proof parameter. The combined Lean build with the real proof imported and the final axiom audits are pending.

## Build and audit

Run from the repository root on Linux with elan, Python 3, curl, Git, GNU tar, and sha256sum.

```sh
bash check.sh
```

The script uses Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. It downloads and checks the pinned project 04 source archives by default. To reuse a local project 04 tree, set `PROJECT04` to its absolute path. Logs and build products go under `.waring-build/`. The script audits the core application first, then the full application including the positive-summand results. Set `FRESH=1` to add a separate `leanchecker --fresh Waring` replay.

The OpenAI modules under `src/OAI/` are included under the accompanying [Apache 2.0 license](OAI_LICENSE).
