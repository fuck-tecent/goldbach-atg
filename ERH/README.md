# ERH Lean formalization (Lean 4.36.0 port)

This directory contains a Lean 4.36.0 port of the `ExtendedRiemannHypothesis`
development from [`openai/math`](https://github.com/openai/math) (`lean/OAI`,
originally written for Lean 4.34.1), together with the transitive OAI
dependencies needed to build its main theorems.

## Contents

- `src/OAI/NumberTheory/ExtendedRiemannHypothesis/`: the ERH development and
  its main results (`Main.lean`: Dedekind zeta critical line, Riemann
  hypothesis, Hecke and Artin L-functions).
- `src/OAI/Probability/Perceptron/`, `src/OAI/LinearAlgebra/SpectralBooks/`,
  and `src/OAI/Analysis/AffineBernstein/`: copied transitive OAI dependencies
  used by ERH.
- The `OAI.NumberTheory.Transcendence` dependency closure now lives in the
  top-level `Transcendence/` directory and its Lean 4.36.0 port is built by
  the `Transcendence` Lake target.
- The Lake library target `ERH` is defined in the repository root
  `lakefile.toml` with `srcDir = "ERH/src"` and options
  `-DautoImplicit=false`, `-DmaxHeartbeats=20000000`.

## Toolchain and build

- Lean: `leanprover/lean4:v4.36.0` (`lean-toolchain`).
- Mathlib: commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
  (`lake-manifest.json`).

From the repository root:

```sh
lake build ERH
```

The full build of all 20,414 ERH targets succeeds. The main theorems in
`OAI.NumberTheory.ExtendedRiemannHypothesis.Main` have no `sorry`; their
`#print axioms` reports only `[propext, Classical.choice, Quot.sound]`:

- `dedekindZeta_criticalLine`
- `riemannHypothesis`
- `exists_heckeLFunction`
- `exists_artinLFunction`

## Porting patches

The upstream files were adapted to the Lean 4.36.0 / pinned Mathlib APIs and
to local compilation in this repository. There are 76 modified upstream Lean
files. Representative changes:

- API migrations: `padicValNat` -> `multiplicity`
  (`Place/Log.lean`, `CFT/Existence.lean`), `Topology.IsInducing`,
  `BoundedContinuousFunction` coercion/smul simplification with
  `Pi.smul_apply`, `Submonoid.fg_iff` finite-set generator form
  (`TensorHeight/Weights.lean`), and `Set.Finite` conversions.
- Arithmetic/ideal bridges: `Ideal.absNorm_eq_natCard` and
  `Ideal.ramificationIdx` updates in `LFunction/Galois.lean`,
  `Primes/Digit/Exists.lean`, `Primes/FrobRestrict.lean`,
  `Transcendence/Arith/Place/{Unramified,Log}.lean`,
  `Transcendence/Arith/Local/FiniteLevel.lean`, and
  `ExtendedRiemannHypothesis/FormalConjectures.lean`.
- Completion/topology: explicit `AbsoluteValue.Completion.toCompletion`
  wrappers in `LFunction/Hecke.lean` and `Place/Defs.lean`; subtype
  continuity in `TensorRate/Compactness.lean`; explicit set
  representatives in `PeriodRelations/Frobenius/Density.lean` and
  `TensorHeight/Boundary.lean`; cluster-point proofs in
  `Schanuel/Cube/{Geodesic,Plane}.lean`; and the natural-order Zorn form
  `zorn_ge_nonempty₀` for minimal price existence.
- Concrete proof repairs: replaced the local placeholder in
  `Resonance/Secant/Accounting.lean` with a proof using `rho_pos`; fixed
  term/induction shapes in `TensorRate/{NoFork,StrictComparison}.lean`,
  `TensorHeight/{FiniteGeneration,Weights}.lean`, and variational
  heat/BCF lemmas (`Variational/{HeatTilt,HeatLogBCF,BoundedC1,BcfEvalRingHom,
  ProductMarkLaw}.lean`).
- `ProductMarkLaw.lean` passes explicit `f`/`g` to
  `fractional_log_moment_prod_add` and unfolds the RHS recursion before
  matching, avoiding a kernel `isDefEq` timeout in Lean 4.36.0.

No production Goldbach files, task catalogues, trusted import lists, or
verification records were changed by this port.
