# Transcendence Lean formalization (Lean 4.36.0 port)

This directory contains the Lean 4.36.0 port of the
`OAI.NumberTheory.Transcendence` development from
[`openai/math`](https://github.com/openai/math) (`lean/OAI`, originally
written for Lean 4.34.1), together with its transitive OAI dependency closure.

## Contents

- `src/OAI/NumberTheory/Transcendence/`: the full 11,725-file upstream
  Transcendence tree.
- `src/OAI/`: the 93 additional OAI modules outside Transcendence needed by
  its transitive import closure.
- The Lake library target `Transcendence` is defined in the repository root
  `lakefile.toml` with `srcDir = "Transcendence/src"`, globs `OAI.+`, and
  options `-DautoImplicit=false`, `-DmaxHeartbeats=20000000`, and `-M 64000`.

## Toolchain and build

- Lean: `leanprover/lean4:v4.36.0` (`lean-toolchain`).
- Mathlib: commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
  (`lake-manifest.json`).

From the repository root:

```sh
LEAN_NUM_THREADS=1 lake build Transcendence
```

Run memory-heavy modules one at a time; the current list is tracked in
`heavy.json` at the repository root.
