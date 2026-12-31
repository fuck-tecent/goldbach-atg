# External Lean sources for the missing MA inputs

Local download directory:

```text
/home/karl/github.com/fuck-tencent/external-lean/
```

Target pinned environment in `goldbach-atg`:

```text
Lean:    leanprover/lean4:v4.36.0
Mathlib: fc4f59e577feb1a4956671bc04ac18aaaf8cd842
```

None of these sources are currently vendored into `goldbach-atg`, its Lake manifest, or its trusted
import snapshot. Adding them requires copying/vendoring or an explicit reviewed dependency; do not
run `lake update`.

---

## 1. `baker-linear-forms-lean`

- Upstream: https://github.com/carlok/baker-linear-forms-lean
- Local path: `/home/karl/github.com/fuck-tencent/external-lean/baker-linear-forms-lean`
- Commit: `a562a25965b096d0f21b6ff3d6b1d51875927aef`
- License: Apache-2.0
- Toolchain: Lean `v4.36.0`
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — **matches our pin**
- Size: 35 modules in `BakerLinearForms/`, ~6,963 lines
- Status: Palomar registered (PALOMAR-2026-12-04-000041); LeanPool PR #1185 port

### What to import

```lean
-- Whole development (also gives the main theorem):
import BakerLinearForms

-- Baker's theorem module:
import BakerLinearForms.Basic.baker_linear_forms_in_logarithms

-- Hermite–Lindemann / Lindemann–Weierstrass part:
import BakerLinearForms.Basic.Axioms
import BakerLinearForms.Basic.LindemannWeierstrass
```

### Key declarations

- `BakerLinearForms.baker_linear_forms_in_logarithms_theorem`
  (`Solution.lean`, statement also in `Challenge.lean`):
  qualitative Baker theorem with constant term.
- `BakerLinearForms.Transcendence.baker_linear_forms_in_logarithms`
  (`BakerLinearForms/Basic/baker_linear_forms_in_logarithms.lean`): unrestricted internal form.
- `BakerLinearForms.hermite_lindemann` (`BakerLinearForms/Basic/Axioms.lean`):
  if `u ≠ 0` and `Complex.exp u` is algebraic over `ℚ`, then `u` is transcendental over `ℚ`.
- `BakerLinearForms.Transcendence.baker_number_field_basis`
  (`BakerLinearForms/Basic/baker_number_field_basis.lean`).
- `LindemannWeierstrass.linearIndependent_exp'` in
  `BakerLinearForms/Basic/LindemannWeierstrass.lean` (Yuyang Zhao's Lindemann–Weierstrass
  development from Mathlib PR #28013).

### Caveat

Qualitative Baker theorem only: **no effective lower bounds** (Baker–Wüstholz/Matveev) are included.
`Challenge.lean` intentionally has a `sorry`; use `Solution.lean` or the library theorem.

---

## 2. `analytic-number-theory-lean4` — Ingham short-interval primes

- Upstream: https://github.com/HayunPark/analytic-number-theory-lean4
- Local path: `/home/karl/github.com/fuck-tencent/external-lean/analytic-number-theory-lean4`
- Commit: `79dd9fa47281a6887e33e9f10a4658c38abec14c`
- License: MIT
- Toolchain: Lean `v4.36.0` — **matches our pin**
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — **matches our pin**
- Relevant directory: `lean/short-interval-primes/` (106 `.lean` files; 60 modules in `receipt.json`;
  ~21,815 lines in the README summary)
- Report: `lean/short-interval-primes/REPORT.md`
- Receipt/audit: `receipt.json`, `kernel.json`, `Audit.lean`; claims zero `sorry`, zero custom
  axioms, `nanoda` kernel check

### What to import

The directory uses flat module names (for example `import TrackARegion`, `import TargetDraft`).
The headline declaration is in:

```text
lean/short-interval-primes/TargetDraft.lean
```

with dependencies rooted at `TrackARegion.lean` and the other modules in the same directory.
There is currently no `short-interval-primes` Lake library target in the root `lakefile.toml`; the
repository's reproduction script is:

```bash
python3 scripts/verify_all.py short-interval-primes
```

To use it in `goldbach-atg`, vendor the dependency closure (or the whole
`lean/short-interval-primes/` directory) under a distinct source directory/library in the Lake
configuration, then import:

```lean
import TargetDraft
```

### Key declarations

- `control_ingham_short_primes` (`TargetDraft.lean`):

  ```text
  (∀ θ, 5/8 < θ → Tendsto (fun x => (ψ(x + x^θ) − ψ(x))/x^θ) atTop (𝓝 1)) ∧
  (∀ ε > 0, ∃ C > 0, ∀ᶠ n, p_{n+1} − p_n ≤ C · p_n^(5/8+ε))
  ```

- `ShortPrimes.track_a` — assembly theorem used by `control_ingham_short_primes`.
- `ShortPrimes.prime_in_interval`, `ShortPrimes.primes_of_psi_limit`,
  `ShortPrimes.gap_from_short_intervals` in `PrimeGap.lean`.
- `ShortPrimes.*` and `Salt.*` internal modules carry the zero-free/zero-density/VMT inputs.

### Caveat

README states this is an AI-assisted formalization; proofs are kernel-checked and `nanoda`-checked,
but theorem statements and literature interfaces have **not yet been human-expert reviewed**.
It adapts SALT and PNT+/this repository's Ingham zero-density development. It is not a small
import: expect 60+ modules and nontrivial compilation time.

---

## 3. `TauCeti` — Ingham transfer / prime-number-theorem infrastructure

- Upstream: https://github.com/TauCetiProject/TauCeti
- Local path: `/home/karl/github.com/fuck-tencent/external-lean/TauCeti`
- Commit: `0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba`
- License: Apache-2.0
- Toolchain: Lean `v4.38.0-rc2` — **does not match** our `v4.36.0` pin
- Mathlib: `3b556f815b813d7d43e156c4ffc2c07abb413ce0` — **does not match** our pin

### Relevant files / declarations

- `TauCeti/NumberTheory/LSeries/InghamExponent.lean`
  - `TauCeti.inghamExponent`
  - `TauCeti.exists_inghamExponent_eq`
  - `TauCeti.le_inghamExponent_of_mul_log_rpow_le`
  - `TauCeti.exists_rpow_eq_and_inghamExponent_le`
- `TauCeti/NumberTheory/LSeries/SmoothedSum/ZeroFreeRegion.lean`
  - `TauCeti.LSeries.norm_sum_sub_mul_le_of_zeroFreeRegion` — Ingham's transfer theorem
- `TauCeti/NumberTheory/Chebyshev/ShortInterval.lean`,
  `TauCeti/NumberTheory/Chebyshev/DeLaValleePoussin.lean`,
  `TauCeti/NumberTheory/LSeries/RiemannZeta/ZeroFreeStrip.lean`
- `TauCeti/NumberTheory/DirichletCharacter/LFunction/PrimeNumberTheorem/Basic.lean`

### Caveat

Not directly importable under the pinned `goldbach-atg` toolchain/Mathlib without porting. It
provides the transfer theorem/Ingham exponent, not a standalone `control_ingham_short_primes`
with the explicit 5/8 prime-gap conclusion found in the HayunPark repository.

---

## 4. `fugue-formal-pnt` — Ingham zero-free ↔ ψ-error equivalence

- Upstream: https://github.com/rmorleysmith/fugue-formal-pnt
- Local path: `/home/karl/github.com/fuck-tencent/external-lean/fugue-formal-pnt`
- Commit: `ca6a301eba33a31aaa360a480320490aca1efddd`
- License: Apache-2.0
- Toolchain: Lean `v4.34.1` — **does not match** our `v4.36.0` pin
- Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612` — **does not match** our pin

### Relevant files / declarations

- `Ingham/Basic.lean`: `Ingham.ZeroFreeRight`, `Ingham.PsiError`
- `Ingham/Main.lean`:
  - `Ingham.psiError_of_zeroFreeRight`
  - `Ingham.psiError_seven_eighths_of_openAI`
  - `Ingham.psiError_of_RH`
- `Ingham/Equivalence.lean`:
  - `Ingham.zeroFreeRight_iff_psiError`
  - `Ingham.riemannHypothesis_iff_psiError`
  - `Ingham.openAIStatement_iff_psiError`

### Caveat

This is the **conditional/equivalence** form using zero-free hypotheses (RH or OpenAI's
zero-free statement), not an unconditional short-interval prime-existence theorem. It also
depends on `PrimeNumberTheoremAnd` and Lean `v4.34.1`; it is reference material, not a drop-in
import for `goldbach-atg`.

---

## Import priority for `goldbach-atg`

1. **Already local (no download needed):** PNT and PNT in arithmetic progressions from
   `Mathlib.NumberTheory.LSeries.WeakPNT`:
   `Chebyshev.tendsto_psi_div_atTop`, `Nat.isEquivalent_primeCounting`,
   `Nat.isEquivalent_card_prime_modEq`, and the qualitative small-gap lemmas. Note these do **not**
   give the quantitative `x^(5/8+ε)` short-interval statement.
2. **Best match for Ingham short intervals:** `analytic-number-theory-lean4` commit
   `79dd9fa...` — exact Lean/Mathlib match; candidate to vendor `short-interval-primes/` and expose
   `control_ingham_short_primes`.
3. **Best match for Baker/Hermite–Lindemann:** `baker-linear-forms-lean` commit `a562a259...` —
   exact Lean/Mathlib match; Apache-2.0; vendor the 35-module `BakerLinearForms` tree.
4. **Reference only unless ported:** `TauCeti` and `fugue-formal-pnt` (toolchain/Mathlib mismatches;
   the former for Ingham transfer, the latter for zero-free equivalence).

No external files have been added to `goldbach-atg` yet; this file only lists the downloaded
sources and import targets for a later vendoring decision.
