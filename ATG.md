# Status and verification legend

* **Dead:** Closed analytically, refuted, or shown insufficient for the stated encoding.
* **Pending:** Work in progress or partially established; not yet proved or disproved.
* **Verified:** Kernel-checked or source-checked library result, or an explicitly identified
  independently audited paper result. This is a component verdict, not necessarily a solved route;
  paper evidence is never implied to be Lean-verified.
* **Unstarted:** Open, with no substantive work yet; untried.

---

# MA1 — ATG path consolidation

**Milestone type:** survey and consolidation. No new Lean declarations in the port. No Type-II
estimate is claimed.

This milestone rearranges the ATG routes that were surveyed in `~/github.com/openai/math/lean` into a
single ranked document, and records the structural findings that determine which of them can pay.
It supersedes the ad-hoc path list in `Tensor.Dual.md`, which remains the detailed survey of the
`Transcendence/Tensor/Dual` subtree.

- **Predecessors in the port:** M258–M281 (`atg_type_ii.lean`, 0 `sorry`, all audits
  `[propext, Classical.choice, Quot.sound]`).
- **Scope of the survey:** ~2000 files across 8 subtrees of `openai/math`.
- **Toolchain:** `openai/math` is `leanprover/lean4:v4.34.1` / Mathlib `d13f23b723b8`; the port is
  v4.36.0 / `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Nothing was imported across the two.
- **Verification convention:** **[V]** = statement read directly in the source and checked;
  **[S]** = directory-survey result, not individually re-read.

---

## 1. The target

For even `N`, `U = ⌊N^{1/5}⌋₊`, and `a_m = Σ_{d|m, d>U} μ(d)`:

```text
rawTypeII N  =  Σ_{m,n > U, 2mn < N}  a_m · Λ(n) · Λ(N − m·n)
RawTypeIILittleO  :  ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, Even N → |rawTypeII N| ≤ ε·N
```

The ATG interface is `ATGTypeIIInterface` (M258.3.1): a system with `signed_height_gain`
(`|signedPairing| ≥ εN ⟹ εN ≤ height`) and a witness with `height ≤ o(N)`, giving
`rawTypeII_of_atgInterface : ATGTypeIIInterface → RawTypeIILittleO`. Both M272's
`BombieriTypeIIInterface` and M278's `rawTypeII_littleO_of_structuralDualGain` are the same shape
with a certificate in place of the height.

---

## 2. The obstruction chain that shaped M272–M281

| milestone | finding |
|---|---|
| **M259** | four candidate bilinear inequalities all fail: Vandermonde blocks are full rank; `r_c ∈ {0,1}` both occur so no per-prime gain; `K_N^(root) ≍ N`, `K_N^(fibre) ≍ N log N`; single-copy `log rank = O(log N)` |
| **M270** | `actual_incidence_gain_budget_conflict`: `e·N ≤ r log p ≤ log\|A\| ≤ δ·N` with `δ < e` is impossible — the budget cannot be the Archimedean log-size of the same nonzero integer carrying the `p^r` divisibility |
| **M271** | `not_fixedTypeIIHeightGain`: the exact pointwise gain proposition is false at `N = 24` (`\|rawTypeII 24\| = 2(log 2)² ≈ 0.9609 > 3/4` while `fixedTypeIIHeight 24 ≈ 0.6533 < 3/4`) |
| **M276** | `rawTypeIILittleO_iff_nonempty_bombieriInterface`: gain + bridge + budget is **equivalent** to the open Type-II estimate — a reformulation, not a route |
| **M279** | `localData_not_imply_bombieriGain`; and the fixed-residue determinant is `2^e` with `e = mn+1 = Θ(N)`, so the integer nonvanishing witness has `Θ(N)` log-size |
| **M281** | the gain is exactly a size comparison: `BombieriTypeIIGain N C ⟺ \|C.signedValue\| ≤ C.independentDegree`; with `independentDegree ≈ N^{4/5}` this is a **power saving**, strictly stronger than `o(N)` |

The library states the M270 obstruction itself, as a lemma:
`LocalEstimates/EmbeddingRates/Rates.lean:135 rate_abs_log` — **[V]**
`Rate K (fun _ σ => |log ‖σ x‖|) (2 · height x)`.

---

## 3. The paths, ranked by fit

### 3.1 `Transcendence/Tensor/Dual` — best fit

The framework's object is a degree-`n` polynomial with integer coefficients:

```text
F(x) = Σ_{i : Fin n → I} f(i) · ∏_k x(i k)
splitDot f j a b   =   the j-th Taylor coefficient of F(a + t·b)
PairVanishes f θ a b   ⟺   F(a + t b) has a zero of order > θ·n at t = 0
```

| declaration | file:line | content | status |
|---|---|---|---|
| `norm_splitDot_step` | `Dual/SplitPowerLocal.lean:98` | `‖splitDot f j a b‖ ≤ exp((c(D+F+4) + H − (θ'−θ)P)·n)` — a signed bilinear contraction bounded by format + coefficient height + entry size − multiplicity gain; `c` is 1 archimedean / 0 ultrametric | **[V]** |
| `PairVanishes.far` | `Dual/SplitPowerLocal.lean:145` | `D+F+4+H < θ·P` and `splitDot f 0 Y 0 ≠ 0` ⟹ `‖Y − a‖ > e^{H−P}` (root separation) | **[V]** |
| `splitDot` / `PairVanishes` | `Dual/SplitPower.lean:88`, `:124` | the definitions; `splitDot_zero : splitDot f 0 a b = Σ_i f(i)·∏_k a(i k)` | **[V]** |
| `Multiplicity.assemblyStep` / `LaurentMultiplicity.assemblyStep` | `Dual/Multiplicity.lean:533`, `:523` | `f` with `\|f i\| ≤ 2^(10^6·B·(h/g)·n)`, `splitDot f 0 Y Y ≠ 0`, and `PairVanishes f θ a b` on every atom of price `≤ w−g` | **[V]** |
| `mesh_separate` | `Dual/Separation.lean:278` | a small integral signed functional, nonzero on the target, annihilating cheap algebraic-integer atoms | **[V]** |
| `eventually_compress` / `eventually_tp_span` | `Dual/Symmetric.lean:128`, `:148` | many symmetric copies cost only `ε·n` extra bits | **[V]** |

**This is the closest thing in the library to the missing bridge, and it is discharged.**

### 3.2 `Pressure/Sector` — budget on the multiplier's valuation

`Pressure/Tag/Contraction.lean:24 Laws.contract` — **[V]**: contract a degree index by a signed sum
with arbitrary multiplier `u`, pay `log v(u)` out of the score, and `b.pressure p ≤ a.pressure p`.
The budget sits on the **multiplier's valuation**, not on the output's Archimedean size — M270's
obstruction escaped by construction. `Laws` is discharged (`Pressure/Sector/Proof.lean:19`).

Budget half: `Transform.pick` (`Comparison.lean:102`) makes the cost `w·log|t|/(m·n)`,
`Transform.bound` (`Transform.lean:141`) bounds degrees linearly, and
`Graded.count` (`Count.lean:45`) gives `log (Iic (n•d)).card / n → 0` — **[V]**, so the cost is
`o(N)`. `repeat_rate` (`Kernel.lean:62`) gives multiplicity with no normalized loss.

### 3.3 `Reflection/Fan` — the digit-split

- `Fan/Theorem.lean:10 splitting` — **[S]** exact additive decomposition in the ring into up to
  `Q+3` pieces at `10000·log² Q` extra log-width (`o(Q)`, hence `o(N)` for `Q ≤ N`).
- `Fan/Spectral.lean:67 decompose` — **[S]** a **linear** partition of unity of operators, hence
  applicable to signed combinations.
- `Fan/Pad.lean:167 pads_exist` — **[S]** `log card H ≤ log card G + Q^{-496}`.

This is M279.3's "digit-split / filtered-power reduction", already proved.

### 3.4 `Reflection/FrobRead` — the Frobenius read

`FrobRead/Propagation.lean:63 press_frob`, `FrobRead/MaskPrice.lean:21 maskPrice_frob` — **[S]**:
adding a copy leg for a genuine prime-field signal costs additive `Aq/t → 0`, using
`ZMod.pow_card_pow : z ^ q ^ i = z` — the same engine as the port's `z^N = z^{mn+1}` in `F_p`.
Caveat: `FrobCover` is assumed, discharged only at `Activation/Extraction/Residue.lean:47`.

### 3.5 `Primes/Digit` — unit adjustment

`Primes/Digit/Balance.lean:44 exists_balanced_generator` — **[V]**:
`∃ C > 0, ∀ I principal, I.absNorm = e^{dh} ⟹ ∃ y, ⟨y⟩ = I ∧ ∀ σ, e^{h−C} ≤ ‖σ y‖ ≤ e^{h+C}`,
with `C` uniform in the prime. **It weakens M270's obstruction rather than removing it**: `p^r | A`
forces `log N((A)) ≥ r log p`, and the balanced generator has Archimedean size
`(1/d)·log N((A)) + O(1)`, so `e ≤ δ` becomes `e ≤ [K:ℚ]·δ`. It would only pay over a tower of
growing degree.

`Comparison/Saturation.lean:27 Saturation` — **[V]**:
`n·(τ·Δ·log q − C/R) ≤ J.readCost V (fun e i => Q.res (o i e)) (F.scale τ)` — multiplicity `n`
linear on the gain side, a single read in the product group on the cost side.

### 3.6 `Reflection/Mirror` — tried, insufficient

M280 added `mirror_reveal_center_le` to `openai/math` (build 9144 jobs, audits clean). It gives
`Cₙ ≤ √2·n·log q` with no `MirrorData` hypothesis, so the two-sided package is
`n log q (I∞ − 5/T) ≤ Cₙ ≤ √2 n log q`. Both sides scale as `n log q`, so if `n log q = o(N)` the
lower bound cannot certify an `εN` gain, and if `n log q ≥ εN` the upper bound is not `o(N)`.
**Closed as insufficient.** (The numeral `I∞ = (√2−1)/2` in M280.1 is not kernel-checked; the `√2`
is — `Plane` is `WithLp 2` and `width_pair : width {a,b} = dist a b`.)

---

## 4. Structural finding: `a = b` is degenerate

For `n` and `j`, with `a = b`:

```text
splitPower n j a a i  =  Σ_{s ∈ powersetCard j univ} ∏_{k∉s} a(i k) · ∏_{k∈s} a(i k)
                      =  C(n, j) · ∏_k a(i k)
```

so `splitDot f j a a = C(n,j)·splitDot f 0 a a`, every derivative is proportional to the value, and
`PairVanishes f θ a a` collapses to `F(a) = 0`. Equivalently `F(a + t a) = (1+t)^n F(a)` — no
vanishing at `t = 0` unless `F(a) = 0`.

**The framework's multiplicity of vanishing lives in the direction `b − a`.** A single-leg encoding
(`n = 3`, `I = M ⊕ N ⊕ P`, all coordinates from the weight function `a`) therefore has **no
multiplicity room at all**, and cannot use `Tensor/Dual`. The Type-II sum must be presented as a
genuinely bilinear form with `a ≠ b`.

---

## 5. The step-4 theorem, candidate form

answer.md step 4 asks for "a geometric lower bound that retains the signed bilinear information";
§5 asks "whether the geometry can detect cancellation between arithmetic weights attached to a
shared multiplicative index while keeping the additive target `N` fixed". The candidate statement
is a **nonvanishing theorem for an algebraic-integer auxiliary object, whose geometric lower bound
is coupled to the signed Type-II sum** — and the library already proves the general form of it
(§3.1, `Multiplicity.assemblyStep`).

```lean
/-- Step-4 theorem, candidate form. -/
structure GoldbachBilinearATG (N : ℕ) where
  n : ℕ                              -- multiplicity (degree of the auxiliary form)
  I : Type                           -- characters mod N, plus a unit
  f : (Fin n → I) → ℤ                -- the auxiliary algebraic-integer object
  a b : I → ℂ                        -- the two legs of the bilinear form
  Y : I → ℤ                          -- the target point
  D F H P θ θ' w g d : ℝ
  hD : (Fintype.card I : ℝ) ≤ exp D            -- format complexity
  hf : ∀ i, |(f i : ℝ)| ≤ exp (F * n)          -- coefficient height
  ha : ∀ i, ‖a i‖ ≤ exp H
  hb : ∀ i, ‖b i‖ ≤ exp H
  -- (1) nonvanishing on the target
  hne  : splitDot f 0 Y Y ≠ 0
  -- (2) cheap-locus vanishing: order θ·n on every configuration of price ≤ w − g
  hvan : ∀ a' b', price a' ≤ w - g → price b' ≤ w + d → PairVanishes f θ a' b'
  -- (3) bridge: the signed Type-II sum is the first derivative against the legs
  hbridge : splitDot f 1 a b = 2 * (n.choose 2) * φ N * rawTypeII N
  -- (4) multiplicity excess at the Goldbach pair
  hgain : c * (D + F + 4) + H - (log N + 2 * log n) / n ≤ (θ' - θ) * P
```

Then `norm_splitDot_step` at `j = 1` gives `|rawTypeII N| = o(N)`.

**The bridge (3)** uses the character expansion `T_II(N) = (1/φ(N)) Σ_χ χ(−1) D_χ conj(P_χ) + O_ε(N^ε)`
with `I = Chars ⊕ {1}`, `a(1) = 1`, `b(1) = 0`, and `f` supported on `n`-tuples with exactly two
equal character coordinates. Then `splitPower n 1 a b i = 2·a(χ)·b(χ)` on that support, so the
multiplicity enters as `C(n,2)` and amortizes the fixed costs. `F = 0` because `f` is `0/±1`.

| obligation | status |
|---|---|
| (1) nonvanishing | **discharged** — `Multiplicity.assemblyStep` |
| (2) cheap-locus vanishing | **discharged** — same theorem |
| (3) bridge | Goldbach-specific, not formalized |
| (4) multiplicity excess | Goldbach-specific, and this is the real theorem |

**Circularity risk.** Obligation (4) says "the Goldbach pair has price `≤ w − g`". In the library,
price is the `TP` functional — a width × log-cardinality budget — so (4) is the budget problem
restated as a price inequality. What changes relative to M274/M278 is that it is a **ratio**
statement (`h/g`), not an absolute degree: `Multiplicity.lift`'s coefficient height is
`10^6·B·(h/g)·n`, so the overhead-to-gap ratio is what matters, not an absolute `N^{4/5}`. That is
why this formulation avoids the M281 overshoot — but it does not make (4) easier, only better posed.

**Constants caveat.** `10^6`, `400√θ`, and the `2dθ + 400√θ ≤ g/2` rate are tuned for the library's
separation/transcendence conclusion, not for a magnitude bound. Re-deriving them for an `o(N)`
estimate would be part of the work, and it is not obvious that the `θ·P ≳ 2 log N` requirement
survives.

---

## 6. No-gos and assumed interfaces

- **No bridge statement exists anywhere** in the surveyed trees. `TensorRate/Basic.lean:30 IsPoint`
  requires additivity **for readable `t`** (locally disjoint, non-cancelling), and
  `Spectrum.lean:80 point_iff` characterises the class as monotone semiring homs composed with
  `tensorClass`. A signed contraction is not in that class.
- **No flux lemma, no `log(rank)` height functional, no `o(N)` budget.** Every spec in
  `Transcendence/Tensor` assumes the fixed constant `Width L.supp 100`; the framework is per-copy
  asymptotic in `n`.
- **`Tropical/` is upper-bound only** (`Tropical/Laws.lean:222,239,275,305,482`) — independently
  confirming M263's `tropical_signed_height_gain_fails`.
- **Impossibility results** (useful as no-gos for naive couplings): `Tensor/Robust/Spec.lean:55
  RobustPrice` (a price gap `g` against an overhead `h` must satisfy `u·h < v·g`) and
  `Tensor/Robust/BlockSpec.lean:57 BlockObstruction`. `RobustPrice` is the closest analogue of the
  ATG paper's `modular:thm:diagonals`, but qualitative (`∀ᶠ n`, no `−o(m)`) and a non-existence.
- **A clean negative on budgets**: `TensorRate/Copy/Divisibility.lean:230 least_ramp` — **[S]** a
  `2^n × 2^n` identity-like array requires denominator exponent `n²(2^n − 1)`, precision cost per
  unit `→ 1`.
- **Assumed, no instance anywhere** (repo-wide grep): `Copy.Barrier`/`Sharp`
  (`Copy/Bounds.lean:317,338`), `Copy.Coordinate` (`:392`), `Copy.VolumeBound`, `ModularLaws`
  (`Modular.lean:39`), `CopyLaw`, `DilationLaw`, `Spectral`, `RankLine`, `FrobCover`.
- **Magnitude bounds that do exist carry obstructed budgets**: `log(card I)`
  (`Robust/Table.lean:155 trim`), `n·(log n + h)` (`MatrixApprox/Det.lean:21 norm_det_le`),
  `R^d·remezCost d` (`Shared/Grid/Remez.lean:238 linear_le`).
- `Activation/Arch/Word.lean:44 arch_words` and `:25 arch_le_of_sum_le_exp` are exactly the two
  obstructed magnitude bounds (same-entry Archimedean, and L1).

---

## 7. Next steps

1. **Formalize the bridge (§5, obligation 3).** `I = Chars ⊕ {1}`, `a(1) = 1`, `b(1) = 0`, `f`
   supported on `n`-tuples with exactly two equal character coordinates, and prove
   `splitDot f 1 a b = 2·C(n,2)·φ(N)·rawTypeII N`. This is a pure encoding lemma and is the
   cheapest item on the list.
2. **State `GoldbachBilinearATG` in the port** as a `Prop`/structure, so that the four obligations
   are individually visible and the two discharged ones can be cited.
3. **Reformulate `signed_height_gain` at logarithmic scale.** As stated it demands `ε·N ≤ height`,
   which no framework height can satisfy (`H = log rank ≤ log(N+1)`); `norm_splitDot_step` is stated
   as `log‖κ‖ ≤ (complexity + entry size − gain)·n`.
4. **Investigate obligation (4) as a price inequality**, not a degree inequality — the
   overhead-to-gap ratio `h/g` is the quantity that matters.
5. **Do not re-derive the tropical or L1 cases** (M263, M259.3, `Tropical/`, `arch_le_of_sum_le_exp`).

---

## 8. Caveats

- Nothing here was compiled against the port's pinned toolchain; `openai/math` is v4.34.1.
- **[S]** items are directory-survey results. Read the declaration before relying on it.
- `norm_splitDot_step` bounds a *polynomial-coefficient* contraction (`splitPower n j a b i` is a
  product of `j` of the `n` coordinates). Whether the Goldbach witness can be presented in that
  shape is the first thing to check, and it is not checked here.
- The `Multiplicity` / `LaurentMultiplicity` / `NoisyProbe` chain is discharged via explicit
  `assemblyStep` theorems applied by hand, not `instance`s.
- No production module, trusted import list, or platform catalogue was changed.

---

# MA2 — `Multiplicity.assemblyStep` and the character-atom bottleneck

**Milestone type:** source audit and paper-level arithmetic encoding. No new Lean declaration in the
port, and no Type-II estimate is claimed. This milestone qualifies MA1 §5: the generic assembler is
proved, but its output is not yet a Goldbach probe with the prescribed bridge support.

## 1. Exact scope of the assembler

`OAI/NumberTheory/Transcendence/Tensor/Dual/Multiplicity.lean:523,533` proves

```lean
LaurentMultiplicity.assemblyStep [Arith.TransferLaws] [RobustPrice] : LaurentMultiplicity
Multiplicity.assemblyStep        [Arith.TransferLaws] [RobustPrice] : Multiplicity
```

Both declarations were checked in the native OpenAI environment and have exactly the axioms
`[propext, Classical.choice, Quot.sound]`. The input classes also have assembled versions:
`Arith.TransferLaws.assembled` and `RobustPrice.assembled` are combined in
`Transcendence/PadicLogarithms/Theorems.lean:158-167` to produce
`LaurentMultiplicity.assembled`.

For a prescribed wire/triple-generated target `Y`, layout, lift, and numerical parameters, the
assembler eventually produces an integral functional `f` satisfying:

```text
|f i| ≤ 2^(10^6·B·(h/g)·n),
splitDot f 0 Y Y ≠ 0,
PairVanishes f θ a b
```

for every pair satisfying the corresponding algebraic-integer `Atom` house and price conditions.
The numerical hypotheses include

```text
0 < g ≤ d ≤ h,   1 ≤ d,
2dθ + 400√θ ≤ g/2,
```

together with the `IsTarget`, width, format-cardinality, and entropy hypotheses in `Dual/Spec.lean`.

Thus this is the right assembler for the **probe-existence and local-vanishing mechanism**. It is
not by itself the Goldbach-specific geometric lower bound: its nonvanishing assertion concerns the
prescribed target `Y`, not `Dχ`, `Pχ`, or `rawTypeII N`.

The matched continuation is `Dual/SplitPowerLocal.lean:145 PairVanishes.far`. Its decisive budget is

```text
D + F + 4 + H < θ·P,
```

where `D` is format complexity, `F` is probe coefficient height, `H` is entry size, and `P` is the
proximity/amplification scale. A Goldbach application must therefore control all of these, not
merely construct algebraic-integer coordinates.

## 2. Literal `(Dχ, conj Pχ)` is not an algebraic-integer atom

`Atom.integral` requires every coordinate to lie in `qbar` and be integral over `ℤ`. The literal
character sums contain `Λ(r)=log p`; for a prime `p`, `log p` is transcendental. Consequently the
termwise weighted coordinates are not algebraic-integer coordinates. Although an aggregate could
accidentally cancel to an algebraic number, there is no general uniform proof that the aggregated
`Dχ` and `Pχ` satisfy `Atom.integral`.

This is a representation problem, not a reason to reject the assembler.

## 3. Exact prime-power algebraic-integer repair

For integers `r,s`, separate the logarithmic weights from the character values:

```text
Aχ(r) = Σ_{m,n>U, mn<X, n=r} a_m·χ(mr),
Bχ(s) = if X<s<N then χ(s) else 0.
```

Since `a_m ∈ ℤ` and character values are zero or roots of unity, every `Aχ(r)`, `Bχ(s)`, and
complex conjugate `conj Bχ(s)` is an algebraic integer. The original sums are recovered exactly:

```latex
D_\chi=\sum_r\Lambda(r)A_\chi(r),\qquad
P_\chi=\sum_s\Lambda(s)B_\chi(s),
```

and

```latex
D_\chi\overline{P_\chi}
=\sum_{r,s}\Lambda(r)\Lambda(s)\,
  A_\chi(r)\overline{B_\chi(s)}.
```

This exact decomposition includes prime powers and does not require a separate Abel-summation
approximation. The nonnegative logarithmic weights remain outside the algebraic atom. If a linear
observation vanishes componentwise, its weighted sum also vanishes.

However, `splitDot` is generally multilinear, not linear in the whole atom. Therefore this formula
does not by itself permit the logarithmic weights to be inserted into a generic probe conclusion; a
compatible polarization or contraction is still required.

## 4. House bounds and TP-cheapness are different problems

For the unweighted components, roots of unity retain modulus one under every embedding
`σ : qbar →+* ℂ`. Crude summation bounds therefore give plausible polynomial-in-`N` houses, or
`B=O(log N)` after normalization. Splitting `a_m` further into signed divisor terms can reduce the
individual character factors to house at most one, at the cost of a larger format.

The remaining `Atom` condition is substantially harder:

```text
TP at w-g for the base atom,
TP at w+d for the direction,
for every embedding σ (and every nonzero Laurent evaluation parameter when lifted).
```

`TP` is an asymptotic exact tensor-supply condition (`ShortSupply` of tensor powers), not a norm or
magnitude estimate. Neither a house bound nor GRH's estimate for `|Pχ|` implies it. A proof at the
canonical complex embedding also does not cover arbitrary conjugate character tensors.

Thus the natural first arithmetic target is an **integral prime-power character atom with uniform
all-conjugates house and TP bounds**. Its construction remains open.

> **Status update (MA2.1):** the *house* half of this target is now proved for the MA2 §3 format
> (`ma2_house.lean`, kernel-checked): `house(A_χ(r)) ≤ N(N+1)/2 ≤ N²` and `house(B_χ(s)) ≤ 1` for
> every embedding, i.e. `B = 2·log₂ N` in the `AllConjugateHouse` form of `ma11b2_b4.lean`. The
> `TP` half is unchanged and remains open; see MA2.1.

## 5. `PairVanishes` is not automatically the shared-character correlation

For an atom pair `(a,b)`, consider

```text
Q(t) = Σ_w f(w)·∏_{k=1}^r (a(w_k)+t·b(w_k)).
```

`PairVanishes f θ a b` says that the Taylor coefficients of orders `j≤θr` vanish. The degree-one
coefficient is

```text
Σ_w f(w)·Σ_{s=1}^r b(w_s)·∏_{k≠s} a(w_k).
```

By contrast, Goldbach needs essentially

```text
Σ_χ χ(-1)·Dχ·conj(Pχ),
```

with one shared character index. The generic degree-one coefficient contains independent word
indices and `r-1` factors of `a`; degree zero contains no `Pχ`, and higher degrees contain higher
powers. No direct identification with the Type-II correlation follows.

In particular, MA1 §5's proposed bridge support—tuples with exactly two equal character
coordinates—cannot simply be imposed on the output of `Multiplicity.assemblyStep`. The assembler
produces some functional nonzero on `Y`; it does not guarantee that this functional has that
prescribed support. Accordingly, MA1's “discharged” labels for nonvanishing and cheap-locus
vanishing are **generic assembler statements**, not independently discharged Goldbach obligations.
The Goldbach application needs either:

* a proof that the assembler's actual probe is compatible with the bridge; or
* a specialized assembly theorem allowing the required probe/target format.

The `j=0` target nonvanishing alone is not the signed bilinear bridge.

**Scope note (MA8.1):** this correction closes only the *prescription shortcut* — it does not
declare the character candidate or the two-equal-character support route dead. The two paths
above (probe compatibility, specialized assembly theorem) remain open; see MA8 §6 and MA8.1.

## 6. Additional obligations before the assembler can close step 4

Even after house and TP-cheapness, the following remain:

1. **Probe–correlation bridge.** Align a mixed-degree `splitDot f j a b` with the signed Type-II
   character sum, including the shared index and `χ(-1)` factor.
2. **Target representation and proximity.** Supply the wire/triple-generated `IsTarget` format and,
   for `PairVanishes.far`, the required closeness to its integral target.
3. **Global size budget.** Absorb the probe height `2^(10^6·B·(h/g)·n)` and prove
   `D+F+4+H<θP` (or the appropriate `θ',θ` variant in `norm_splitDot_step`).
4. **Uniformity in `N`.** The assembler is eventual in the tensor-copy parameter for each fixed
   setup. Goldbach varies the character alphabet, houses, modulus, and target with `N`; the eventual
   threshold and all price estimates must be controlled accordingly.
5. **Principal character.** Treat its main-term contribution separately; the nonprincipal GRH bound
   does not apply to it.
6. **Exact-zero versus quantitative smallness.** `PairVanishes` gives exact local vanishing at
   `t=0`, not directly an `o(N)` bound at `t=1`. It must be used through a legitimate separation,
   product-formula, or contradiction argument.

> **Status update (MA2.2):** the current-assembler raw `PairVanishes.far` proximity in obligation 2
> is **refuted for the exact MA2 §3 character direction leg**. The `IsTarget` half is satisfiable
> and vacuous (`exists_isTarget_lift`). The closeness `‖Y i − a i‖ ≤ e^{H−P}` together with
> `D+F+4+H < θ·P` and `θ ≤ 1/2` forces covered atom coordinates to be within
> `e^{−8}·(card I)^{−2} < 1/2` of `{0,1}` (or `{0,±1}` at nonzero-sign coordinates). The direction
> coordinate `conj B_χ(s)` has norm `1`, and the principal-character base coordinate `A_{χ₀}(r)` is
> a rational integer that is outside `{0,1}` for some prime power of the format. The exact
> prime-power decomposition itself is unaffected; see the split in MA2.2.

The original full-rank/incidence-encoding obstruction also remains: `assemblyStep` does not make
the Goldbach tensor cheap.

## 7. Assessment and next concrete targets

The proposed reading is viable as a **research program**, and it avoids M281's fixed-degree
power-saving equivalence because it uses the split-power probe machinery rather than
`BombieriTypeIIGain`. The bottleneck is not algebraic integrality alone; the exact prime-power
decomposition above addresses that part.

The next three concrete targets are, in order:

1. define the finite integral prime-power character format and prove its house bounds — **closed in
   MA2.1** for the MA2 §3 coordinate format; the `IsTarget`/wire representation of §6 is a separate
   node and is unchanged;
2. prove uniform all-conjugates TP-cheapness and target proximity — the current-assembler raw
   `PairVanishes.far` proximity is **refuted in MA2.2** for the exact character direction leg; the
   `TP` half is unchanged and remains open;
3. construct a compatible target/probe polarization carrying the signed shared-character
   correlation, then verify the numerical and uniformity budgets.

Until targets 2 and 3 are met, `Multiplicity.assemblyStep` supplies the local mechanism but does
not close `answer.md` step 4. No production module, trusted import list, or platform catalogue was
changed.

---

# MA2.1 — uniform all-conjugates house bounds for the prime-power character format (MA2 §4 closed)

**Milestone type:** Lean formalization of the MA2 §4 house estimate for the MA2 §3 prime-power
character format, plus a paper-level scope remark on the literal weighted atom. No `TP`-cheapness,
no assembler conclusion, and no Type-II estimate is claimed. No production module, trusted import
list, or platform catalogue was changed.

## 1. What is now kernel-checked

`ma2_house.lean` (namespace `B1B1Port.MA2House`, Lean 4.36.0 with the pinned Mathlib, zero `sorry`,
axioms `propext`, `Classical.choice`, `Quot.sound`; checked with `lake env lean ma2_house.lean`)
proves the three claims of MA2 §4 for the unweighted components `A_χ(r)`, `B_χ(s)` and
`conj B_χ(s)` of MA2 §3, uniformly in the character `χ`, the modulus `N`, the cutoff `U`, the
indices `r, s`, and the embedding `σ`. The character statements carry only the minimal hypothesis
`[NeZero N]`.

**Roots of unity.** `norm_map_eq_one_of_pow_eq_one`: if `x ∈ qbar` satisfies `x^k = 1` with `k > 0`,
then `‖σ x‖ = 1` for every `σ : qbar →+* ℂ`. Consequently `norm_map_charVal_le_one` and
`norm_map_conjCharVal_le_one` give `‖σ(χ a)‖ ≤ 1` and `‖σ(conj χ a)‖ ≤ 1`, while
`norm_map_char_apply_le_one` gives the same bound for every endomorphism `σ : ℂ →+* ℂ`.

**House bound for the base component.** `norm_map_AchiBar_le` proves, for every `σ : qbar →+* ℂ`,

```latex
\lVert \sigma(A_\chi(r)) \rVert \;\le\;
\sum_{\substack{(m,n)\in\mathrm{typeIIPairs}(U,N)\\ n=r}} |a_m| ,
```

whose right-hand side is independent of `χ` and `σ`. `achiFiber_sum_le` and `weightSum_le` bound it
by `Σ_{m ≤ N} |a_m| ≤ N(N+1)/2 ≤ N²`, and `norm_map_BchiBar_le_one` and
`norm_map_conjBchiBar_le_one` give `‖σ(B_χ(s))‖ ≤ 1` and `‖σ(conj B_χ(s))‖ ≤ 1`. The same estimate
is also proved directly for endomorphisms of `ℂ` on the complex component of `ma2_prime_power.lean`
(`norm_map_Achi_le`).

**Framework packaging.** The bound is stated in the vocabulary of `ma11b2_b4.lean` (`IntegralAtom`,
`AllConjugateHouse`, `SourceCheap`). With the common parameter `B = 2·log₂ N`:

* `AchiAtom_allConjugateHouse_two_logb` and `charFormat_allConjugateHouse_two_logb`: the base atom
  `r ↦ A_χ(r)` and both direction atoms `s ↦ B_χ(s)`, `s ↦ conj B_χ(s)` satisfy
  `AllConjugateHouse B` simultaneously;
* `charBaseAtom_allConjugateHouse` and `charDirAtom_allConjugateHouse`: the same for the joint
  atoms indexed by `(χ, r)` and `(χ, s)`, i.e. uniformly over the whole character alphabet;
* `AchiAtom_integralAtom`, `BchiAtom_integralAtom`, `conjBchiAtom_integralAtom`: the integrality
  half;
* `AchiAtom_sourceCheap` and `conjBchiAtom_sourceCheap`: with integrality and the house bound
  discharged, `TP` is the only remaining hypothesis for a cheap leg.

The `qbar` atoms are the MA2 §3 components, not a new encoding: `AchiBar_coe`, `BchiBar_coe` and
`conjBchiBar_coe` prove that their coercions to `ℂ` are exactly `Achi`, `Bchi` and `star (Bchi …)`
of `ma2_prime_power.lean`.

**Split format.** `splitBaseAtom_allConjugateHouse` proves the third claim of MA2 §4: the split
(signed divisor) atom, whose coordinate at index `⟨(m,n), d⟩` with `d | m`, `d > U` is
`μ(d)·χ(m n)`, satisfies `AllConjugateHouse 0`. `AchiBar_eq_sum_splitBaseAtom` shows that the split
coordinates sum back to `A_χ(r)`, and `card_splitIndex` records the cardinality of the larger
format.

`allConjugateHouse_mono` records that the house bound is monotone in `B`, so a larger shared
parameter can be used freely.

## 2. What the closed node does not cover

* **`TP`-cheapness is untouched.** The sibling node `tp-cheapness` (all-conjugates `TP` at `w−g`
  and `w+d`) is exactly as open as before: `TP` is an asymptotic tensor-supply condition, and no
  part of this milestone addresses it.
* **No assembler conclusion.** `Multiplicity.assemblyStep`, `norm_splitDot_step` and
  `PairVanishes.far` are unchanged, and nothing about `T_II(N)` is claimed.
* **The weights stay outside the atom.** `Λ(r) = log p` is not algebraic, so the repaired format
  keeps the logarithmic weights outside the coordinates, exactly as in MA2 §3; the house bound is
  per-coordinate and does not bound the weighted sums.
* **Format cardinality.** The assembler's premise `card I ≤ 2^B` is not formalized in this file.
  For the natural joint index type `Chars × {0,…,N}` it is satisfied at the same `B = 2·log₂ N`,
  since `φ(N)(N+1) ≤ (N−1)(N+1) = N² − 1 < N² = 2^B` for `N > 1`; this one-line remark is
  paper-level.

## 3. The literal weighted atom is refuted as a house-bearing atom (paper-level)

The node `house-bounds` can only be about the MA2 §3 format. For the literal MA1 §5 atom the
coordinates are

```latex
D_\chi=\sum_p \log p\cdot c_p,\qquad
c_p=\sum_{p^k}A_\chi(p^k)\in\overline{\mathbb Z},
```

and similarly for `P_χ`. The logarithms of distinct primes are `ℚ`-linearly independent, so Baker's
theorem on linear forms in logarithms gives: if `D_χ` (or `P_χ`) is algebraic, then it is `0`.
Hence the "accidental cancellation to an algebraic number" left open in MA8 §5 cannot occur except
in the trivial case, and those coordinates have no house at all. This is paper-level only (Baker's
theorem is not available in the pinned Mathlib); it is recorded in the scope note of
`ma2_house.lean`, not formalized.

## 4. Viewer sync

Node `house-bounds` is `verified` with evidence `ma2_house.lean` and difficulty `0`; the sibling
node `tp-cheapness` stays `unstarted`. `ATG.json` is synchronized with this status change and with
the MA2.2 split below.

---

# MA2.2 — split: generic squeeze, character-direction no-go, base arithmetic, and vacuous format

**Milestone type:** a split series consisting of a kernel-checked numerical squeeze, a scoped
character-direction proximity no-go, a separate principal-base reduction with numerical and
asymptotic arithmetic, and a vacuous `IsTarget` construction. The main no-go is for the exact MA2
§3 direction leg under the current assembler's `θ ≤ 1/2` and the raw `Y−a` hosting of
`PairVanishes.far`. No `TP`-cheapness, no assembler conclusion, and no Type-II estimate is claimed.
No production module, trusted import list, or platform catalogue was changed.

This split does **not** refute the exact prime-power decomposition `A_χ(r)`, `B_χ(s)`, its algebraic
integrality, its exact recovery identities, or the MA2.1 house bounds. Those results are unchanged.
The failure concerns only the additional proximity demanded by the stated `PairVanishes.far`
application. The base arithmetic is independent supporting evidence: the main direction-leg verdict
in part B does not depend on parts C or E.

## A. Generic numerical squeeze (kernel-checked)

`ma2_target_proximity.lean` (namespace `B1B1Port.MA2Target`, Lean 4.36.0 with the pinned Mathlib,
zero `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`; checked with
`lake env lean ma2_target_proximity.lean`) imports the library's own `IsTarget`, `EntryLift`,
`splitPower`, `splitDot`, `PairVanishes`, and `PairVanishes.far`. Its generic component is
independent of the character atoms.

The structure `Proximity` packages the numerical hypotheses `0 < n`, `card I ≤ e^D`,
`|f i| ≤ e^{F·n}`, `|Y i| ≤ e^H`, `splitDot f 0 Y 0 ≠ 0`, `0 ≤ P`, and
`D+F+4+H < θ·P`, together with the current assembler's rate `θ ≤ 1/2` and the additional
closeness `‖Y i − a i‖ ≤ e^{H−P}`. The vanishing hypothesis is deliberately omitted: the squeeze
is a consequence of the budget and closeness, not a refutation of vanishing by itself.
`Proximity.squeeze` and `Proximity.lt_half` prove

```latex
\lVert Y_i-a_i\rVert
\;<\;e^{-H}\,(\operatorname{card}I)^{-2}\,e^{-2F-8}
\;\le\;e^{-8}\;<\;\tfrac12
\qquad\text{for every coordinate }i .
```

`Proximity.int_coord` shows that a rational-integer atom coordinate must equal the target value,
hence be `0` or `1` for an identity-lift wire/triple target. `Proximity.norm_lt_two` gives
`‖a‖_∞ < 2`, while `Proximity.dirLeg` and `Proximity.not_dirLeg_of_norm_ge_one` show that the raw
direction `Y−a` has all coordinates of norm `< 1/2`. The declarations `isTarget_int_valued` and
`isTarget_lift_int_valued` apply the library's `IsTarget.zero_or_one`: the latter gives `0` or
`±1` only at a coordinate read with nonzero sign. Unread coordinates are not constrained.

### A.1 The squeeze is the content of the proximity obligation

`θ ≤ 1/2` and `D+F+4+H < θ·P` give `P > 2·(D+F+4+H)`. Nonvanishing on `Y` forces `F ≥ 0` (some
`f i ≠ 0`) and `H ≥ 0` (some `Y i ≠ 0`), and `D ≥ log(card I)`. Hence

```latex
e^{H-P}<e^{-H-2(D+F+4)}
\;\le\;e^{-H}\,(\operatorname{card}I)^{-2}\,e^{-2F-8}
\;\le\;e^{-8} .
```

So the atom must be `0/1` (or `0/±1` at coordinates covered with nonzero sign) to within
`e^{−8}·(card I)^{−2}` in every covered coordinate, and the raw direction `Y−a` must be uniformly
smaller than `1/2`. The same arithmetic applies to `norm_splitDot_step` only when the cheap base is
identified with the integral target (`a−e=Y`, so `e=a−Y`) and the relevant gain is at most `1/2`;
it is not a statement about arbitrary specialized rates.

## B. Exact character-direction proximity no-go (current assembler)

The kernel-checked declarations `norm_star_Bchi_eq_one`, `charDirAtom_no_proximity`,
`charDirAtom_no_far_package`, and `literalDirLeg_no_proximity` isolate the main verdict. The MA2
§3 direction coordinate is `conj B_χ(s) = conj χ(s)`, a root of unity at every admissible unit
index, so `‖conj B_χ(s)‖ = 1 > 1/2`. The literal leg also has
`‖conj P_{χ₀}‖ ≥ log(N/2) > 1/2` for even `N ≥ 4`.

Therefore no package **satisfying the additional closeness hypothesis** can host these exact raw
direction legs: `PairVanishes.far` uses the direction `Y−a`, while the squeeze forces that vector
to be uniformly smaller than `1/2`. This does not refute `PairVanishes` or `PairVanishes.far`
without closeness, and it does not refute the prime-power decomposition. The conclusion is scoped
to the current assembler's `θ ≤ 1/2`; it is not a theorem about arbitrary specialized rates or
about unrelated target/separation mechanisms. The literal bound is stated as `> 1/2`, since at
`N = 4` it is only `log 2 < 1`.

## C. Principal base coordinate: reduction, numerics, and asymptotics

### C.1 The reduction (kernel-checked)

`Achi_principal_exists_intCast` shows that `A_{χ₀}(r)` is a rational integer. The declarations
`charBaseAtom_proximity_principal` and `charBaseAtom_proximity_principal_lift` then force
`A_{χ₀}(r) ∈ {0,1}` for the identity lift, or `∈ {0,±1}` at every coordinate covered with nonzero
sign by a general entry lift. In particular, the `{0,±1}` assertion for **every** prime power of the
format requires a lift covering all those coordinates with nonzero sign; unread coordinates are not
constrained. For `(r,N) = 1` the port's convention gives

```latex
A_{\chi_0}(r)=S\!\left(\left\lceil\frac{N}{2r}\right\rceil\right),
\qquad
S(Y)=\sum_{U<m<Y,\ (m,N)=1} a_m ,
```

and `A_{χ₀}(r) = 0` for `(r,N) > 1`.

### C.2 The arithmetic statement is false (numerics)

`ma2_target_proximity.py` computes `A_{χ₀}(r)` for every prime power of the format with a correct
Möbius sieve:

| `N` | `U` | prime powers `r` in the format | `A_{χ₀}(r) ∉ {0,1}` | `A_{χ₀}(r) ∉ {0,±1}` | largest magnitude |
|---|---|---|---|---|---|
| 2000 | 4 | 57 | 36 | 25 | 37 |
| 20000 | 7 | 225 | 164 | 144 | 233 |
| 200000 | 11 | 1087 | 1003 | 798 | 1331 |
| 10⁶ | 15 | 3434 | 3244 | 2726 | 4186 |
| 2·10⁶ | 18 | 5450 | 5056 | 3733 | 6256 |

(Prime powers with `(r,N) > 1` have coordinate `0` and are counted in the total.) The first failures
are `N = 20` (`r = 3`, `A_{χ₀}(r) = −1`) for `{0,1}` and `N = 32` (`r = 3`, `A_{χ₀}(r) = −2`) for
`{0,±1}`. For every even `N ≤ 2000` with a nonempty format, except `10, 12, 14, 16, 18, 24, 30, 36,
42, 48, 60, 90, 210` (where every principal-character coordinate is `0`), some principal-character
coordinate is outside `{0,1}`; for `{0,±1}` the additional exceptions are
`20, 22, 26, 28, 40, 54, 66, 84, 120, 150`.

### C.3 The arithmetic statement is false for all large `N` (paper)

Choose primes `p₁ < … < p₅` near `U^{1/4}` with `p₁p₂p₃p₄ > U ≥ p₃p₄p₅` and `p_i ∤ N` (PNT), and put
`m = p₁⋯p₅ ≍ U^{5/4} = N^{1/4}`. The divisors of `m` above `U` are exactly `m/p₁, …, m/p₅, m`, so

```latex
a_m=\sum_{d\mid m,\ d>U}\mu(d)=5\cdot 1+(-1)=4 .
```

By Ingham's theorem (a prime in `[x, x + x^{5/8}]` for large `x`), the open intervals
`(N/(2(m+1)), N/(2m))` and `(N/(2m), N/(2(m−1)))` contain primes `r₁, r₂`. Their lengths are
`N/(2m(m+1))` and `N/(2m(m−1))`, respectively, both asymptotic to `N/(2m²) = t/m` at
`t ≈ N/(2m)`, which exceeds `t^{5/8}` for large `N`. Openness gives the strict inequalities

```latex
m<\frac N{2r_1}<m+1,
\qquad
m-1<\frac N{2r_2}<m .
```

Consequently `⌈N/(2r₁)⌉ = m+1` and `⌈N/(2r₂)⌉ = m`, and neither prime can divide `N`, since the
quotients are nonintegral. Moreover `r₁` is in the format via the pair `(m,r₁)`, while `r₂` is in
the format via `(m−1,r₂)`; both `r_i` exceed `U`. Then `S(m+1) − S(m) = a_m = 4`, which no walk
confined to `{0,±1}` can absorb. A concrete instance is `U = 10⁶`,
`m = 31·37·41·43·47 = 95041567`, `a_m = 4`, interval exponent `0.633 > 5/8`.

## D. The `IsTarget` format half is satisfiable and vacuous

`exists_isTarget_lift` realizes any target with a coordinate equal to `1` as a wire target by an
entry lift, at the wire price `dist s t · bits I`. Thus the `IsTarget` representation is not the
obstruction, and nothing in this construction constrains the Goldbach content. Its constant-row
lift also illustrates why nonzero-sign coverage must be stated separately when the base arithmetic
is applied to a general lift.

A side remark on the identity lift: `IsTarget` tensors are products of diagonal indicators and
`reindex` only permutes, so an `IsTarget` on the character format forces `φ(N)+1 = ∏|A_k|^{c_k}`
with `c_k ∈ {2,3}` and `|supp Y| = ∏|A_k|`; in particular `φ(N)+1` must be powerful.

## E. Scope and corrected root-degree note

* **What part B closes.** The proximity cannot be supplied for the exact MA2 §3 character direction
  leg under the current assembler's `θ ≤ 1/2` and the raw `Y−a` hosting. Part C independently
  refutes the induced principal-base arithmetic under the stated lift coverage. Neither statement
  refutes the prime-power decomposition or every possible atom/target mechanism.
* **Principal character in the format.** The base-leg half uses `χ₀`, which must be in the format
  for the bridge to be the full signed correlation (MA2 §6.5, MA11.2.10). A route that excluded `χ₀`
  would lose the principal main term in the bridge.
* **Correct root-degree scope.** In `PairVanishes.far`, `H` bounds the integral target `Y`, not the
  root atom, so a zero target permits `H=0`; the root-atom house must not be inserted there. For
  the separate `norm_splitDot_step` reading with the cheap base identified with the integral target,
  the standard root house is `H=log(N^(1/r)+1)`, which satisfies `H≤log 2+(log N)/r` and
  `H≥(log N)/r`. Also `q^(1/r)−1` is **not** bounded above by `(log q)/r`: since `e^x−1>x`, the
  correct statement for `r≥log N` is `q^(1/r)−1≤2(log q)/r`. With `F≥0`, the squeeze gives
  `|a(q)|<e^{-H}(card I)^{-2}e^{-8}≤N^{-1/r}(card I)^{-2}e^{-8}`. Hence the upper estimate
  `2(log N)/r` meets this bound if `r>2e^8(card I)²N^{1/r}log N`. This is only a sufficient
  condition, not a necessary threshold and not a root-degree no-go. The nodes
  `ma14-l3-target-tp-admissibility` and `root-tp-cheap` are unchanged.
* **Untouched siblings.** `tp-cheapness`, `signed-bridge`, `probe-compatibility` and `rank-one-hvan`
  are exactly as open as before, as is `ma14-l3-target-tp-admissibility` in the root-degree branch.
* **Inputs used.** The direction-leg no-go uses only the library. The base-leg reduction is
  kernel-checked; its refutation is numerical for all tested `N` and paper-level for all large `N`,
  using the PNT and Ingham's theorem on primes in short intervals (not available in the pinned
  Mathlib).

## F. Verification and viewer sync

* `ma2_target_proximity.lean` — Lean 4.36.0 with the pinned Mathlib, zero `sorry`; the listed
  declarations use only `propext`, `Classical.choice`, `Quot.sound`. Check with
  `lake env lean ma2_target_proximity.lean` from the repository root.
* `ma2_target_proximity.py` — the numerical check of part C.2; run
  `python3 ma2_target_proximity.py 4 400 2`.

In the viewer, `target-representation` is split into `ma2-target-proximity-squeeze` (A),
`ma2-character-direction-proximity` (B), `ma2-character-base-reduction` (C.1–C.2),
`ma2-character-base-asymptotic` (C.3), `ma2-target-format` (D), and
`ma2-root-degree-proximity-scope` (E). The parent is dead only for the scoped character-atom
proximity application; the exact prime-power decomposition is not a child of that negative verdict.
The MA2.1 `house-bounds` node is separately verified with difficulty `0`, while `tp-cheapness`
stays unstarted. `ATG.json` is synchronized with these splits.

---

# MA3 — independent review: concrete rank, perturbation, and summation obstructions

**Milestone type:** external paper review followed by two independent mathematical audits. No new
Lean declaration in the port, and no Type-II estimate is claimed. The source review is
`ATG-review.md`; the question supplied to it is `ATG.question.md`.

The review gives genuine progress by supplying explicit constructions and tests for the current
block. It does not produce a compatible Goldbach atom/probe or a uniform upper bound. Two auditors
independently checked the character factorization, Propositions 1, 4, and 5, and Section 3. They
reported no substantive mathematical error, subject to the scope qualifications below. Proposition
3 should additionally list `0≤P`, matching `norm_splitDot_step`; this omission does not affect its
algebra.

## 1. The exact incidence matrix behind the character pairing

Let `Φ=φ(N)` and let `K` be the diagonal sign matrix `diag(χ(-1))`.  For prime powers, define the
unweighted character components `x_q` and `y_p` exactly as in `ATG-review.md` §1. Then

```text
M_qp = Φ⁻¹·x_qᵀKy_p
     = Σ_{ν,β≥1, q^ν>U, m>U,
          m q^ν + p^β = N, X<p^β<N, (p,N)=1} a_m.
```

The sign matrix is essential: character orthogonality selects `m q^ν+p^β=N`. The half-intervals force
the only possible positive multiple of `N` to be `N` itself, and nonunit terms vanish from the
character vectors. The entries are integers, even though the factorization has cyclotomic entries.

For the unit-restricted Type-II sum,

```text
T^×(N) = Σ_{q,p} M_qp·(log q)·(log p)
```

exactly. The nonunit reflected terms have nonzero Λ only at powers of primes dividing `N`; their
total cost is `Oε(N^ε)`. The even and odd projections of the unsigned character sum are respectively
`+ΦT^×/2` and `-ΦT^×/2`, while the unreflected sum vanishes by the disjoint half-intervals.

**Audit:** all range, parity, orthogonality, prime-power-weight, and nonunit-error checks passed.

## 2. Proposition 1: a large negative-identity incidence submatrix

For arbitrarily large even `N`, the matrix `M` contains `-I_L` with

```text
L ≫ N^(4/5)/(log N)².
```

The rows can be chosen with primes `q>√N`, and the columns with primes `p>X`.

The construction takes triples of primes in disjoint ranges

```text
r≍Y,   q≍Y^4,   p≍10Y^5,   N=rq+p.
```

Then `N` is even, `N≍Y^5`, `U<r`, `q>√N`, and `p>X`. Prime-number-theorem counting and averaging over
`N` give `≫Y^4/(log Y)²` distinct usable rows. After choosing one triple per row, unique
factorization makes the reflected primes distinct and makes every off-diagonal entry zero. On the
diagonal the only factorization is `N-p=rq`, and `a_r=μ(r)=-1`.

The explicit check at `N=112` uses rows `(11,13,17)` and columns `(79,73,61)`, with complements
`3·11`, `3·13`, and `3·17`, respectively; it gives exactly `-I₃`.

### Consequence for corrections

A common decoded correction of rank `<L` cannot reproduce this matrix. More precisely, every matrix
`R` of rank at most `h<L` satisfies

```text
‖(-I_L)-R‖_F² ≥ L-h.
```

This is a mandatory test for any proposed common split-component correction. It concerns
approximation of the matrix itself, not the error of one weighted scalar contraction. It does not
rule out pair-dependent, high-rank, nonlinear, or approximate constructions.

## 3. Lemma 2: the full perturbation family becomes a divisibility test

For `h_j(u)=J_j(a+u e,b)`, the full line-vanishing hypothesis

```text
J_i(a-e,b+t e)=0     for i≤R and every scalar t
```

is equivalent, in characteristic zero, to

```text
(1+u)^(R+1-j) divides h_j(u)       for every j≤R.
```

It suffices to know the vanishing at `R+1` distinct values of `t`. Expanding
`F(a-e+zb+w e)=Σ d_ik z^i w^k` and setting `w=zt` gives `d_ik=0` for `i+k≤R`; substituting `w=1+u`
proves the divisibility. The converse follows by expansion around `u=-1`.

Consequences:

* if `deg h_j≤R-j`, then `J_j(a,b)=0`;
* a nonzero affine `h₁` cannot survive when `R≥2`;
* at `R=1`, the only possible nonzero affine form is proportional to `1+u`;
* if `h_j(u)=C(A+uB)^ℓ` with `A≠0`, then necessarily `R+1-j≤ℓ`.

This is a reusable necessary-and-sufficient test for the exact `hvan` hypothesis omitted from early
short summaries. It applies without any matrix structure.

The rank-one terminology still requires care: an abstract one-parameter direction `e` need not
decode to a rank-one matrix. Proposition 1 applies only after proving the appropriate decoded rank
bound.

## 4. Proposition 3: no saving from the pure single-extra-coordinate normalization

For a homogeneous form with one distinguished coordinate `w`, a pure shift
`e=(δ,0,0)`, and a universal readout of `(xᵀKy)^k`, the review computes the exact cost of shrinking
`δ`. Homogeneity and Lemma 2 force the complementary exponent to be at least the multiplicity
allowance. The resulting coefficient-height comparison shows that, after taking the `k`th root and
undoing normalization, the Archimedean estimate supplied by `norm_splitDot_step` alone is at least
as large as the trivial `e^(2H)` bound.

This rigorously rules out a saving from that specific pure single-coordinate implementation. The
statement should include `0≤P`; all other important restrictions are already stated: exact
polynomial identity for all `x,y`, one distinguished coordinate, pure shift, nonzero target pairing,
and the full vanishing family.

The conclusion is only about the **numerical right-hand side of the existing norm theorem**. It
does not lower-bound the actual correlation or exclude several interacting coordinates, non-pure
shifts, nonlinear encodings, approximate vanishing, or a sharper arithmetic estimate.

## 5. Proposition 4: absolute reflected-prime summation is unconditionally too large

For infinitely many even `N`,

```text
Σ_{X<p<N, p prime} |c_(N-p)|·log p ≫ N.
```

The proof uses triples `N=rq+p` with

```text
r between Z^(1/4) and Z^(1/3),
q between Z/r and 2Z/r,
p between 3Z and 4Z.
```

Both `r,q` exceed `U`, and `p>X`. The only contributing ordered factorizations of `rq` are `(r,q)` and
`(q,r)`, so

```text
c_rq = -log q-log r = -log(rq).
```

Prime-number-theorem partial summation gives `≫Z²/(log Z)²` triples. Unique factorization prevents
double counting after grouping by `(N,p)`, and averaging over `O(Z)` possible even `N` yields the
claimed `≫N` absolute sum.

Thus perfect evaluation of every fixed-`p` inner sum followed by the triangle inequality over `p`
cannot prove uniform `o(N)`. This says nothing against cancellation between different `p` before
taking absolute values.

## 6. Proposition 5: individual GRH character bounds do not determine the correlation

Under Dirichlet GRH, the review constructs **synthetic** real weights `w_j`, supported on units in
`X<j<N`, with:

* `0≤w_j≤log j`;
* support size asymptotic to `N/log N`;
* exact principal mass `Σ_j w_j=P_χ₀`;
* nonprincipal character estimates `|Σ_j w_jχ(j)|≪√N(log N)²`;
* but signed correlation `Σ_{k<X} c_k w_(N-k)≤-cN log N` for some absolute `c>0`.

The construction combines smoothed semiprime boxes with a principal-mass correction supported on
primes. The box masses, GRH smoothed character estimates, support sizes, and correction multiplier
were independently checked.

Therefore the listed support, nonnegativity, size, sparsity, principal-mass, and individual
character bounds are insufficient to prove the desired correlation estimate. This does not obstruct
arguments using the actual prime support, additional character identities, or cross-modulus
correlations. The weights are deliberately not claimed to be prime-supported.

## 7. External mean-square input: sparse exceptions, not uniform Type II

The review cites Zhou–Zou–Yang–Miao–Yang, *A mean-square estimate for the binary Goldbach problem
under Dirichlet GRH* (Hexagon 2612.01454v1). Its source reports a Lean 4.36.0 proof of

```text
Σ_{Z<N≤2Z} |G(N)-N·𝔖(N)|² ≪ε Z^(19/8+ε)
```

under primitive Dirichlet GRH, with only the three standard logical axioms and GRH as an explicit
premise. Human mathematical review is still pending, and this external result has not been imported
into the present development.

Combined with the reviewed GRH/Vaughan reduction, it gives, for every fixed `A>0`,

```text
#{even N∈(Z,2Z] : |T_II(N)|>N/(log N)^A}
  ≪_(A,ε) Z^(3/8+ε).
```

This is a real almost-all/exceptional-set consequence, but individual exceptional integers remain
uncontrolled. It does not solve the uniform target.

## 8. Logarithmic algebraic independence is not currently available

Section 3.2's aggregate algebraic-entry argument is explicitly conditional on algebraic
independence of prime logarithms (only suitable quadratic monomials are needed there). The linked
`openai/math/lean/docs/382.md` is a scope/comparator page, not evidence of a proved theorem in this
context. Its linked `ComparatorChallenges/ComplexLogarithms.lean` declarations contain `sorry`.

Accordingly, this conditional argument is not an available input. The split-prime matrix/rank
argument needs no logarithmic-independence hypothesis and is unaffected.

## 9. Effect on the current block

The review supplies three durable design rules:

1. **Write the actual polynomial `h_j(u)` and apply Lemma 2** before trying to prove any price or
   height estimate.
2. **State the correction's rank after decoding** and test it against the `-I_L` incidence matrix.
3. **Track the exact normalization divisor**; a pure extra-coordinate shrink can erase the entire
   nominal norm-estimate saving.

These are genuine constraints on the joint atom/probe construction. They do not rule out arbitrary
ATG methods, nonlinear or high-rank encodings, pair-dependent corrections, or sharper arithmetic
estimates. No compatible cheap atom, signed bridge, or independent uniform budget has yet been
constructed, so the project remains blocked at the same joint-existence problem, now with sharper
tests.

No production module, trusted import list, or platform catalogue was changed.

---

# MA4 — a root-degree encoding that makes the atoms algebraic, and the sharp budget

**Milestone type:** paper-level derivation from the MA3 setup and the `Tensor/Dual` statements,
with the algebraically checkable parts now formalized in
`research/b1b1-port/ma4_root_degree.lean`. No Type-II estimate is claimed. The open
Diophantine-approximation and finite-place discussions remain paper-level; the caveats in §4
apply.

This milestone advances the block in three ways: it resolves the type-level incompatibility between
the bridge and the probe theorem, it quantifies the budget obligation sharply, and it closes the
finite-place route.

## 1. The root-degree encoding

MA3 §4's prime-power repair makes the components `Aχ(r)`, `Bχ(s)` algebraic integers, but the
logarithmic weights still have to live in `a`, `b`, so it does not resolve the type-level block. A
different encoding does.

For a root degree `r ≥ 1`, with index type `I = Q ⊕ P ⊕ {1}`, put

```text
a_r(q) = q^(1/r) − 1   (q ∈ Q)      a_r|_P = 1     a_r|_1 = 1
b_r(p) = p^(1/r) − 1   (p ∈ P)      b_r|_Q = 0     b_r|_1 = 0
```

`q^{1/r}` is a root of `x^r − q`, which is Eisenstein at `q`. Hence `q^{1/r}` is an algebraic
integer of degree `r`, and all its conjugates have modulus `q^{1/r}`. Therefore

```text
a_r, b_r : I → qbar  are algebraic integers,
house  B = log₂(N^(1/r) + 1) ≈ (1/r)·log₂ N
```

so `Atom.integral` (`Dual/Spec.lean:37`) is type-compatible, and the house is small rather than
large.

With `f` supported on `n`-tuples carrying exactly one `Q` and one `P` coordinate,

```text
splitPower n 1 a_r b_r i  =  (q^(1/r) − 1)(p^(1/r) − 1)
splitDot   f 1 a_r b_r    =  Σ_{q,p} f_qp (q^(1/r) − 1)(p^(1/r) − 1)  =:  A_r
```

and since `r(q^{1/r} − 1) → log q`,

```text
T^×  =  lim_{r→∞}  r² · A_r
```

exactly, because the sum is finite for fixed `N`.

So the bridge is `T^× = lim_{r→∞} r² · splitDot f 1 a_r b_r` with `f = M` integer-valued, and the
transcendence is confined to the limit rather than to the atoms. This is the first encoding found in
which the probe theorem's `Atom` hypothesis and the bridge are simultaneously satisfiable.

## 2. The sharp form of the budget

Putting the bridge's structural requirements into `norm_splitDot_step`:

- the bridge needs `n ≥ 2`, since `splitPower 1 1 a b i = b(i 0)` makes `a` disappear;
- `card I ≥ card P ≈ N/(2 log N)`, because `b` must index the reflected primes.

At the Archimedean place (`c = 1`),

```text
c·D·n  ≥  2·(log N − log log N − log 2)
```

while `|A_r| ≤ εN/r²` allows only `log N − 2 log r` in the exponent. The gap must be closed by the
multiplicity gain:

```text
(θ' − θ)·P·n  ≥  log N + 2 log r − O(log log N)
```

`Multiplicity.lift` supplies `θ ≤ 1/2`, so with `n = 2`,

```text
P  ≥  log N + 2 log r − O(log log N)
```

Since `he : ‖e i‖ ≤ exp(H − P)`, the obligation is:

> the Goldbach pair must lie within relative distance `≲ (log N)^{O(1)}/(N·r²)` of a cheap atom
> pair, at which the probe vanishes to order `θ'·n`, while at the pair itself it vanishes only to
> order `θ·n`.

This is the sharpest form of the budget derived so far. It uses only the framework's own bound and
the bridge's structural requirements, and it is a strong Diophantine approximation statement.

## 3. The finite-place route runs the wrong way

At finite places `ArchCost` gives `c = 0`, so

```text
‖splitDot f j a b‖_v  ≤  exp((H_v − (θ'−θ)P_v)·n)
```

with no `D` and no `F`. For `a_r(q) = q^{1/r} − 1`, `q^{1/r}` is a non-unit at `v | q` and a unit
elsewhere, so `q^{1/r} − 1` is a unit at every finite place: `H_v = 0`. The bound then gives
`|A_r|_v < 1`, i.e. `A_r` is divisible.

But `A_r` is an algebraic integer, so the product formula gives

```text
|A_r|_∞  =  ∏_{v finite} |A_r|_v^{−n_v}  ≥  1
```

Divisibility at a finite place forces a larger Archimedean size. The framework's finite-place
estimate therefore pushes `|A_r|_∞` up, not down: the product-formula route is the nonvanishing
direction, which is what the framework was built for, not the magnitude-bound direction. It is
closed for the present purpose.

The Archimedean place is the only one that bounds `|A_r|` from above, and it carries the `2 log N`
format cost.

## 4. Status and caveats

| item | status |
|---|---|
| bridge `T^× = lim r² · splitDot f 1 a_r b_r` | derived, exact in the limit |
| `a_r, b_r` algebraic integers, house `(1/r)log N` | derived; resolves the type-level block |
| format cost `2 log N` against an allowed `log N` | **barrier**; the gain must supply `≥ log N` |
| the `N^{-1}`-relative approximation to a cheap atom pair | open, now precisely stated |
| `TP`-cheapness of the `q^{1/r}` atoms in all conjugates | open |
| finite-place / product-formula route | closed, wrong direction |
| Lean formalization (`ma4_root_degree.lean`) | root atoms integral over `ℤ` with house bound; split-power support identity; exact `r² A_r → T^×` limit; sharp budget rearrangement |

Caveats:

- The Eisenstein step and the limit `r²A_r → T^×` are elementary and are stated here with
  confidence. The budget arithmetic in §2 is where a second check is most useful.
- Nothing has been checked against the Lean definitions of `splitPower`, `Atom`, or
  `norm_splitDot_step` beyond what MA2 and MA3 already record.
- The `2 log N` format cost assumes `card I ≥ card P`. Any encoding with a smaller index type would
  reduce it, but the bridge requires `b` to index the reflected primes, so `card P` appears to be a
  floor.
- The `N^{-1}` approximation obligation is stated as a requirement, not as an obstruction. Nothing
  in MA3 rules it out.

No production module, trusted import list, or platform catalogue was changed.

---

# MA5 — corrected root-degree budget: `n>4`, uniform limit, and finite-place repair

**Milestone type:** paper-level mathematical derivation and correction of MA4, with the
algebraically checkable MA5 corrections now formalized in namespace `B1B1Port.MA5` of
`research/b1b1-port/ma4_root_degree.lean`. No Type-II estimate is claimed. This milestone
supersedes MA4 §2's `n=2` specialization and qualifies its “sharp budget” wording.

MA4's exact algebraic bridge survives. Its proposed use of the generic multiplicity assembler does
not survive unchanged: degree eligibility and the assembler's rate inequality impose stronger
conditions. The current concrete `n=2` root-degree implementation cannot obtain positive
multiplicity gain. A general-`n` version is not ruled out; MA3's Lemma 2 supplies a polynomial-factor
test, but no general `R=1` restriction without an additional affineness hypothesis.

## 1. What remains valid from MA4

The following statements are unaffected:

* the positive root `q^(1/r)` is an algebraic integer, and `q^(1/r)-1` satisfies the proved house
  bound in all conjugates;
* the pair-supported split-power evaluation gives the finite double sum
  `A_r=Σ M_qp(q^(1/r)-1)(p^(1/r)-1)`;
* for each fixed `N`, `r²A_r→T^×=Σ M_qp(log q)(log p)`;
* the Archimedean format term has the stated `log N` scale;
* the finite-place product-formula argument points toward nonvanishing, not toward an Archimedean
  upper bound.

These resolve a type-level encoding problem only. They do not show that the generic assembler can
produce the same `f=M` used by the bridge.

### House normalization correction

MA4's approximate house formula should carry an additive constant. From

```text
|σ(q^(1/r)-1)| ≤ q^(1/r)+1 ≤ N^(1/r)+1 ≤ 2·N^(1/r)
```

one gets the uniform bits bound

```text
B ≤ 1 + (log₂ N)/r.
```

For fixed `N` and `r→∞`, this upper bound tends to `1`, not `0`; `N^(1/r)+1→2`. For fixed `r` and
large `N`, MA4's `(1/r)log N` term is the varying part. This correction does not worsen the derived
necessary budget.

## 2. Degree-one eligibility and the assembler force `n>4`

MA4 §2 uses a degree-one bridge. `norm_splitDot_step` permits this only when

```text
1 ≤ θ·n,   hence θ ≥ 1/n.
```

The higher-order family in that theorem is at order `θ'`. If this family is supplied by the current
`Multiplicity.lift` assembler, its parameters satisfy

```text
g≤d,   1≤d,   2dθ'+400√θ'≤g/2.
```

Consequently

```text
2dθ'+400√θ' ≤ d/2.
```

Since `400√θ'>0` for `θ'>0`, this forces the strict bound

```text
θ' < 1/4,
```

which is stronger than the displayed `θ'≤1/2` in the class specification.

Combining degree eligibility with the higher-order bound gives

```text
(θ'-θ)·n < (1/4)·n - 1 = n/4 - 1.
```

In particular, positive gain `θ'>θ≥1/n` requires

```text
n>4.
```

Therefore **MA4's `n=2` specialization has `θ'−θ=0` at best and cannot supply the claimed positive
gain**. The `ma4_root_degree.lean` arithmetic rearrangement is correct as an implication, but its
`n=2` interpretation does not satisfy the degree-one/gain requirements of the proposed assembler
route.

This deduction is conditional on using the current assembler to supply `hvan`; the abstract
`norm_splitDot_step` itself does not impose the assembler's rate inequality.

## 3. Corrected necessary proximity budget

Keep MA4's notation for the necessary format-dominated gain:

```text
L_N = log N + 2 log r - O(log log N).
```

MA4 derives the necessary condition

```text
(θ'-θ)·P·n ≥ L_N.
```

Under the corrected parameter constraints, for fixed integer `n≥5`,

```text
(θ'-θ)·n < n/4-1,
```

so the necessary proximity condition becomes

```text
P > 4·L_N/(n-4).
```

For example, the first possible degree `n=5` requires `P>4L_N`, rather than MA4's `P≥L_N` at `n=2`.
Since `‖e i‖≤exp(H-P)`, this strengthens the required closeness accordingly; at `n=5` it is roughly
fourth-power smaller in `N·r²` up to the remaining logarithmic factors.

This is still a **necessary**, not sufficient, budget. Section 4 explains why “sharp” would be too
strong.

## 4. Lemma 2 gives a factor test, but not a general affine restriction

For fixed `b` and `f`, let

```text
h₁(u) = splitDot f 1 (a+u e) b.
```

Although the degree-one split power contains exactly one `b` factor, its other `n-1` factors are
`a+u e`. Hence `h₁` generally has degree at most `n-1` in `u`, **not** degree one. Affineness is
automatic only at `n=2`, or when separately imposed by a specialized construction.

The correct general conclusion from MA3's Lemma 2 is therefore only the necessary factor

```text
(1+u)^R divides h₁(u),   R=⌊θ'n⌋.
```

Higher-degree `h₁` can carry this factor. No `R=1` conclusion is valid for general `n`.

For the concrete `n=2` model, `h₁` really is affine. If its target value is nonzero and positive gain
holds, then `θ'n>θn≥1`, and a nonzero affine polynomial carrying `(1+u)^R` would force `R=1` and
`h₁(u)=h₁(0)(1+u)`. But this adds no analytic escape: Section 2 already shows that the current
assembler gives no positive gain at `n=2`. For a general-`n` construction, one must compute the
polynomial and its required factor rather than assume this affine exception.

This preserves the direct general-`n` root-degree model as open. It closes the naive `n=2` gain
claim and supplies the exact algebraic test that any higher-degree proposal must pass.

## 5. The MA4 budget is necessary, not a complete sharp budget

MA4's gain lower bound drops the nonnegative `F+4+H` contribution. That is valid for a necessary
inequality, but an actual application must control the full term

```text
n·(D+F+4+H) - (θ'-θ)·P·n.
```

Moreover, the bridge and generic assembler currently want incompatible degrees of freedom:

* the explicit root bridge uses `f=M`, which removes logarithms from the coefficients but does not
  bound their size: `M` is integer-valued, not generally `0/±1`-valued;
* `Multiplicity.assemblyStep` supplies an existential probe with its own potentially large height,
  but no guarantee that this probe equals `M` or has the prescribed pair support.

A separate bounded signed presentation with coefficients `0/±1` would give `F=0`, but no such
presentation has been proved for `M`. One cannot assume the bridge's `f=M`, a trivial coefficient
height, and the assembler's `hvan` simultaneously without proving their compatibility. The corrected
budget is therefore a lower bound for the candidate bridge, not evidence that the generic probe
satisfies it.

The format entropy parameter `B` must also cover the character/prime format, not merely the small
root house. Any probe-height estimate depending on `B·h/g` must include that format cost.

## 6. The root limit needs a uniform diagonal argument

The exact limit `r²A_r→T^×` is for fixed `N`. To deduce `T^×(N)=o(N)`, one must control the
approximation error and the local norm bound together. A sufficient diagonal requirement is:

```text
for every η>0, eventually in even N, choose r=r(N) and n=n(N) with
|r²A_(N,r)-T^×(N)| ≤ ηN/2,
r²|A_(N,r)| ≤ ηN/2.
```

No theorem currently permits the limits in `r` and `N` to be interchanged. The assembler's eventual
threshold may depend on `N`, `r`, the layout, and all price parameters. In particular, proving
`r²A_(N,r)=o(N)` for each fixed `r` and then letting `r→∞` gives the opposite iterated-limit order
from the desired conclusion and is insufficient.

A cleaner sufficient uniform condition is: for every `η>0`, there are thresholds `N₀(η)` and
`r₀(η)`, independent of the other variable, such that

```text
|r²A_(N,r)| ≤ ηN   whenever N≥N₀(η) and r≥r₀(η).
```

Then for each fixed `N≥N₀(η)`, letting `r→∞` gives `|T^×(N)|≤ηN`. The more general diagonal
formulation above permits `r` to depend on `N`, but requires both errors to hold along that same
choice.

The root approximation error can be made explicit. Uniformly for prime inputs bounded by `N` and
for `r≥log N`, Taylor expansion gives a bound of shape

```text
r²A_r - T^× = O((log N)^3·S_N/r),
S_N = Σ_{q,p}|M_qp|.
```

Thus making the bridge error `o(N)` may require `r` to grow with `N` and with the absolute incidence
mass `S_N`. The resulting additional `2 log r` appears in the gain budget above. No estimate for
`S_N`, no choice of `r(N)`, and no uniform assembler threshold currently closes this diagonal step.

This is not a proof that the diagonal step fails. It is a precise extra obligation that was hidden
by taking the fixed-`N` limit first.

## 7. Finite-place correction: the unit claim is false, but the conclusion survives

MA4 §3 says that `q^(1/r)-1` is a unit at every finite place. This is false in general. For example,
with `q=3` and `r=2`, the norm of `√3-1` is `-2`, so it is not a unit at primes above `2`.

The needed normalization is nevertheless valid for a different reason: `q^(1/r)-1` is an algebraic
integer, so at every finite place the ultrametric inequality gives

```text
|q^(1/r)-1|_v ≤ 1,
```

and one may take `H_v=0`. At places above `q`, the positive valuation of `q^(1/r)` also makes the
subtracted element a unit; at other places it need not be one.

The product-formula direction is therefore unchanged, with one further precision. For nonzero
`A_r`, finite-place divisibility forces a lower bound on the **product over all Archimedean places**,
equivalently on the absolute field norm. It does not automatically bound the single selected
canonical embedding: the example `√3-1` has one small and one large Archimedean conjugate. MA4's
single-`|A_r|∞` display therefore requires additional conjugate hypotheses.

Strict divisibility at literally every finite place cannot hold for a nonzero algebraic integer,
since only finitely many places can have positive valuation. But any strict divisibility supplied
by positive local gain pushes the Archimedean norm upward. The finite-place route remains closed
for the desired upper bound, with the unit-based and single-embedding justifications superseded by
the integrality/ultrametric and global-norm formulations.

## 8. Current decisive test and status

The next concrete test is no longer the `n=2` budget. For a general-`n` root construction, first
write the actual polynomial `h₁(u)` and check the necessary conditions

```text
n≥5,   0<θ'<1/4,   1≤θn<θ'n,
R=⌊θ'n⌋,   (1+u)^R divides h₁(u).
```

No affineness or `R=1` requirement is imposed at general `n`. If a specialized readout is affine
and has nonzero target value, then the stronger `R=1`, `h₁(u)=h₁(0)(1+u)` restriction applies; the
general split-power readout has degree up to `n-1` and is not covered by that restriction.

After the polynomial test, prove, for that exact perturbation family:

1. all-conjugates `TP` cheapness and the error-size bound;
2. compatibility with the actual assembler-produced probe;
3. the corrected gain/proximity inequality;
4. the uniform two-variable or diagonal estimate for `r,N`.

If the polynomial-factor test fails, the direct construction fails before any price estimate. If it
holds, cheapness, probe compatibility, and the uniform budget remain open. Nothing here proves
`T^×(N)=o(N)` or closes `answer.md` step 4.

The algebraically checkable MA5 corrections are formalized in `ma4_root_degree.lean`
(namespace `B1B1Port.MA5`): the corrected house bound `B ≤ 1 + log₂ N / r`, the
assembler/eligibility deductions `θ' < 1/4`, `(θ'-θ)n < n/4 - 1`, and `n > 4`, the corrected
proximity lower bound `P > 4L_N/(n-4)`, the degree bound `deg h₁ ≤ n - 1`, the
Hasse-vanishing factor test `(1+X)^R ∣ h₁`, the affine `R ≤ 1` exception, and the abstract
uniform/diagonal-limit implications. The finite-place ultrametric/global-norm correction remains a
paper-level argument; no production module, trusted import list, or platform catalogue was changed.

---

# MA5.1 — the polynomial-factor test, run concretely

**Milestone type:** symbolic computational test of MA5 §8's necessary factor condition. No new Lean
declaration; the test is a `sympy` computation (`/tmp/opencode/ma5_factor_test.py`), not kernel-checked.
No Type-II estimate is claimed.

## 1. The derived degree-one readout

For the pair-supported root construction (one `Q`, one `P`, and `n−2` "one" coordinates), with
perturbation `e`, the degree-one readout is

```text
h₁(u) = splitDot f 1 (a+u·e) b
      = Σ_{q,p} M_qp · (p^(1/r)−1) · ((q^(1/r)−1) + u·e(q)) · (1 + u·e(1))^(n−2).
```

The `(1+u·e(1))^(n−2)` factor comes from the `n−2` padding "one" coordinates (each carries
`a(1)+u·e(1) = 1+u·e(1)`); the `b` factor sits on the unique `P` coordinate, the `Q` coordinate
carries `(q^(1/r)−1)+u·e(q)`.

## 2. Test results

Parameters: `r=2`, `Q={2,3}`, `P={5,7}`, `M={(2,5):1,(2,7):−1,(3,5):2,(3,7):1}`, `e(q)={2:1,3:−1}`.
The multiplicity of `(u+1)` as a factor of `h₁` was computed by successive derivatives at `u=−1`.

| `n` | `θ` range | required `R=⌊θ'n⌋` | `e(1)=1` | `e(1)=2` |
|---|---|---|---|---|
| 5  | `[1/5,1/4)`  | 1     | mult `(u+1)` = 3 → **PASS** | mult = 0 → **FAIL** |
| 9  | `[2/9,1/4)`  | 1,2   | mult = 7 → **PASS**         | mult = 0 → **FAIL** |
| 13 | `[3/13,1/4)` | 1,2,3 | mult = 11 → **PASS**        | mult = 0 → **FAIL** |

For `n=2` (the concrete `ma4_root_degree.lean` implementation) there are no padding ones (`n−2=0`),
`h₁` is affine, and `h₁(−1)` is generally nonzero → **FAIL**, consistent with MA5 §2's "no positive
gain at `n=2`."

## 3. Decisive finding

**The factor test is not unconditionally fatal; it passes iff `e(1)=1`.**

* When `e(1)=1`, `h₁` carries `(1+u)^(n−2)`. Since `R=⌊θ'n⌋ < n/4 ≤ n−2` for `n≥5`, the necessary
  factor `(1+u)^R ∣ h₁(u)` holds (with room to spare).
* When `e(1)≠1`, the multiplicity of `(u+1)` is `0`, so the test fails for every `R≥1`.

Thus the test imposes the sharp perturbation constraint **`e(1)=1`**, rather than blocking the
general-`n` construction outright.

## 4. Interpretation and caveats

* The passing multiplicity `n−2` is **padding-derived** (from the trivial "one" coordinates), not
  from genuine Goldbach incidence structure. Passing the factor test this way does not by itself
  yield genuine cancellation; it is a structural artifact of the pair-supported encoding.
* The real question shifts to **compatibility**: can the assembler's perturbation family satisfy
  `e(1)=1`, the bridge `f=M`, and the cheap-locus vanishing simultaneously? This is MA5 §5's
  bridge/probe compatibility issue, now made concrete.
* The remaining obstacles are unchanged: all-conjugates `TP`-cheapness, bridge/probe compatibility
  (now including `e(1)=1`), the `2 log N` format-cost barrier, and the uniform `r,N` diagonal.

**Caveats.** This is a `sympy` computation at one fixed parameter set, not a Lean proof and not a
universal statement over all `M`, `e`, primes, or `r`. It demonstrates the *structural* dependence on
`e(1)` (the `(1+u·e(1))^(n−2)` factor is exact for the pair-supported form), but the numeric
multiplicities are illustrative. The `e(1)=1` compatibility with the assembler is **not** checked
here. Nothing proves `T^×(N)=o(N)` or closes `answer.md` step 4.

No production module, trusted import list, or platform catalogue was changed.

---

# MA5.2 — correction: `L_N` is the `n=2` value, and the proximity floor is `4 log N`

**Milestone type:** paper-level correction of MA5 §3. No new Lean declaration in the port, and no
Type-II estimate is claimed. Nothing here has been formalized.

MA5 §3 reuses MA4's `L_N = log N + 2 log r − O(log log N)` for arbitrary `n`. That value is the
**`n=2` specialization**: MA4 §2 derived it with `n=2` explicitly, where the format cost
`c·D·n = 2(log N − log log N − log 2)` exceeds the allowed `log N − 2 log r` by exactly
`log N + 2 log r + O(log log N)`. For general `n` the format cost is `c·D·n`, so the gap grows
linearly with `n`.

## 1. The corrected necessary condition

From `norm_splitDot_step` at the Archimedean place (`c=1`) against the target `|A_r| ≤ εN/r²`,

```text
(θ'−θ)·P·n  ≥  (c·(D+F+4) + H)·n − log N + 2 log r − log ε
```

with the parameter values already established in MA4/MA5:

```text
D ≥ log(card I) = log N − log log N − log 2        (card I ≈ N/(2 log N))
F ≥ 0                                              (f = M, integer entries)
H = log 2 + (log N)/r                              (|q^(1/r) − 1| ≤ 2·N^(1/r))
```

so

```text
(θ'−θ)·P·n  ≥  (n−1)·log N + 2 log r + (n/r)·log N − n·log log N + 4n − log ε
```

which is linear in `n`, not constant.

## 2. The corrected proximity requirement

MA5 §2's `(θ'−θ)·n < n/4 − 1 = (n−4)/4` is unaffected, so

```text
P  >  4·[(n−1)·log N + 2 log r + (n/r)·log N − n·log log N + 4n − log ε] / (n−4)
```

| `n` | MA5 §3's `4L_N/(n−4)` | corrected |
|---|---|---|
| 5 | `4 log N + 8 log r + …` | `16 log N + 8 log r + (20/r)·log N − 20 log log N + 80 − 4 log ε` |
| `→ ∞` | `→ 0` | `4 log N − 4 log log N + 16 + (4/r)·log N + O((log r)/n)` |

Since `‖e i‖ ≤ exp(H − P)`, the required relative accuracy is

```text
n = 5     :  ≲ N^(−16 − 20/r) · r^(−8) · (log N)^20
n → ∞     :  ≲ N^(−4 − 4/r)  · (log N)^4
```

Two consequences that MA5 §3 states incorrectly:

* at `n=5` the requirement is **sixteenth-power**, not "roughly fourth-power smaller in `N·r²`";
* as `n→∞` the requirement **floors at `4 log N`** and does not vanish. Larger `n` helps, but only
  from `16 log N` down to `4 log N`, because the format cost `c·(D+F+4)·n` grows linearly and is
  exactly what the gain has to pay for.

The best case the route can reach is therefore `N^(−4)` relative accuracy, not `N^(−1)` as in MA4
and not arbitrarily small as in MA5 §3.

## 3. What is unaffected

* **MA5 §2's `n > 4`.** That deduction uses only `θ' < 1/4` and `θ ≥ 1/n`; it is independent of `P`.
* **MA5.1's factor test and `e(1)=1`.** That is a statement about the multiplicity of `(u+1)` in
  `h₁`, not about `P`.
* **MA4 §1's bridge** `T^× = lim_{r→∞} r²·splitDot f 1 a_r b_r` and the algebraic-integer encoding.
* **MA5 §1's house correction** `B ≤ 1 + (log₂ N)/r`.
* **MA4 §3's closure of the finite-place route.**

## 4. Caveats

* `H = log 2 + (log N)/r` is the entry size of `a_r`, `b_r` only. If a construction uses a different
  padding value than `1` on the unit coordinates, `H` changes and §1 must be recomputed.
* `D ≥ log(card I)` uses `card I ≈ N/(2 log N)`. Any encoding with a smaller index type would reduce
  the format cost, but the bridge requires `b` to index the reflected primes, so `card P` appears to
  be a floor.
* `F ≥ 0` is used as a lower bound. A nonzero coefficient height only worsens the requirement.
* The `n→∞` floor is a limit of the necessary condition, not a statement that the assembler can be
  run at arbitrarily large `n` with all other hypotheses uniform in `n`.

No production module, trusted import list, or platform catalogue was changed.

---

# MA5.3 — both branches of the factor test fail the MA5.2 budget

**Milestone type:** paper-level derivation plus a numerical test at accessible `N`. No new Lean
declaration in the port, and no Type-II estimate is claimed. Scripts:
`/tmp/opencode/ma5_3_test.py`, `/tmp/opencode/ma5_3_validate.py`. These are conditional heuristics,
not proofs.

This milestone answers the question raised after MA5.2: with `n ≤ 4` excluded, is there a candidate
at larger `N` that satisfies MA5.1's factor condition inside the MA5.2 budget? The answer is **no**,
and the gap widens with `N`.

## 1. The factor condition splits into exactly two branches

For the pair-supported bridge `f = M`, `a = a_r`, `b = b_r`, MA5.1 §1 gives

```text
h₁(u) = (1 + u·e(1))^(n−2) · (A' + u·B')
A' = Σ_{q,p} M_qp (q^(1/r) − 1)(p^(1/r) − 1)  =  A_r
B' = Σ_{q,p} M_qp (p^(1/r) − 1)·e(q)
```

MA5 §2 forces `θ' ≥ θ ≥ 1/n`, hence `R = ⌊θ'n⌋ ≥ 1`, so MA3's Lemma 2 requires `(1+u)^R ∣ h₁(u)` and
therefore `h₁(−1) = 0`. That gives two exhaustive branches.

### Branch 1: `e(1) = 1`

The factor `(1+u)^{n−2}` appears, so the condition holds automatically for `n ≥ 4`. This is MA5.1's
passing configuration. But `he : ‖e i‖ ≤ exp(H − P)` with `e(unit) = 1` forces

```text
P ≤ H
```

and then the exponent of `norm_splitDot_step` satisfies

```text
c(D+F+4) + H − (θ'−θ)P  ≥  c(D+F+4) + (1 − θ' + θ)H  ≥  c(D+F+4) + (3/4)H
```

using `θ' − θ < 1/4` from MA5 §2. With `c(D+F+4) ≥ log N − log log N − log 2 + 4` and
`H ≥ (1/r)·log N`,

```text
≥  log N·(1 + 3/(4r)) − O(log log N)
```

against the MA5.2 target `log N − 2 log r`. For `n ≥ 5` and `r ≥ 1` this is at least `8.75·log N`
against `log N`. **Branch 1 is excluded analytically, independently of `N`.**

### Branch 2: `e(1) ≠ 1`

Then `h₁(−1) = 0` forces `A' = B'`, that is

```text
Σ_q C_q·e(q) = A_r ,      C_q = Σ_p M_qp (p^(1/r) − 1)
```

and with `|e(q)| ≤ δ` this gives the necessary lower bound

```text
δ  ≥  ρ  :=  |A_r| / Σ_q |C_q|
```

while the budget requires `δ ≤ exp(H − P)`.

## 2. Numerical test of branch 2

`P = 4 log N` is the MA5.2 large-`n` floor; at `n = 5` the requirement is `P > 16 log N`, so the
budget is smaller still and the verdict is robust to that choice.

| `N` | `r` | `\|A_r\|` | `Σ\|C_q\|` | `ρ` | budget `exp(H−P)` | `ρ`/budget |
|---|---|---|---|---|---|---|
| 2000 | 2 | 8723.8 | 2910.7 | 3.00 | 2.86e-12 | 1.05e12 |
| 8000 | 2 | 111038 | 24291 | 4.57 | 2.21e-14 | 2.07e14 |
| 20000 | 2 | 307037 | 55646 | 5.52 | 8.90e-16 | 6.20e15 |
| 50000 | 2 | 1893983 | 235579 | 8.04 | 3.59e-17 | 2.24e17 |
| 50000 | 4 | 26618 | 15900 | 1.67 | 2.55e-18 | 6.56e17 |

`ρ` stays `O(1)` and grows slowly (`0.93 → 8.04` over `N = 2000 → 50000` at `r = 2`), while the
budget shrinks like `N^(−4+1/r)`. The ratio grows like `N^(4−1/r)`: observed `2.1·10^5` across the
tested range, against `25^3.8 ≈ 1.8·10^5` for the predicted exponent.

`ρ = O(1)` also means `|A_r|` is not small relative to `Σ|C_q|`: there is no strong cancellation in
that ratio at accessible `N`, consistent with MA3's Proposition 4.

**Verdict.** Neither branch can meet the MA5.2 budget, and the gap grows with `N`. Testing larger
`N` makes it worse, not better.

## 3. An indexing bug found and fixed in the `M` construction

MA3 §1's formula ranges over primes `p` with `X < p^β < N`, which includes `p ≤ X` with `β ≥ 2`
(for example `3^10 = 59049 > X`). A first implementation that skipped all primes `p ≤ X` lost about
1.5 % of `T^×`. After the fix,

```text
Σ_{q,p} M_qp·log q·log p   =   Σ_{k<X, (N−k,N)=1} c_k·Λ(N−k)
```

to `3·10^(−16)` relative at `N = 2000, 8000, 20000`. The error did not change the verdict, but it is
recorded so the shortcut is not repeated.

## 4. Scope and caveats

* The test covers `R = 1`, the minimal case. Larger `R` adds conditions and can only worsen it.
* It assumes `f = M`, which the bridge forces.
* `H = log(N^(1/r) + 1)` is the entry size of `a_r`. A different padding value changes `H` and would
  require recomputing §1, but it does not change the branch structure.
* Branch 1's exclusion is analytic and `N`-independent. Branch 2's is numerical over
  `N = 2000 … 50000`; the growth law `N^(4−1/r)` is the reason the conclusion is not expected to
  reverse, but it is not a proof.
* Nothing here rules out a different bridge encoding, a non-pair-supported `f`, or a sharper
  estimate. It rules out the pair-supported `f = M` bridge inside the MA5.2 budget.

No production module, trusted import list, or platform catalogue was changed.

---

# MA6 — the concrete padding probe: exact vanishing, but no Archimedean saving

**Milestone type:** paper-level construction followed by an independent mathematical audit, with the
exact algebraic identities now formalized in namespace `B1B1Port.MA6` of
`research/b1b1-port/ma4_root_degree.lean`. No Type-II estimate is claimed. This records the concrete
`h₁(u)` probe that was tested after MA5, including the normalization and off-by-one details needed
to reproduce it.

The construction is algebraically valid in the positive-gain range `n≥5`, but it is analytically
useless under `norm_splitDot_step`. It is exactly MA5.3's Branch 1. No internal rescaling of the
padding repairs it.

## 1. Ordered pair-supported functional

Write

```text
α_q = q^(1/r)-1,
β_p = p^(1/r)-1.
```

For each `(q,p)`, assign the integer coefficient `M_qp` to **every ordered tuple** having `Qq` in one
position, `Pp` in another, and the unit coordinate in the remaining `n-2` positions. There are
`n(n-1)` such ordered tuples. This permutation-invariant convention is necessary for the displayed
normalization; support alone does not determine it.

The root atoms are `a(Q)=α_q`, `a(P)=a(1)=1`, and `b(P)=β_p`, with `b(Q)=b(1)=0`. Perturb only the
padding coordinate:

```text
e(Q)=0,   e(P)=0,   e(1)=1.
```

For `A_r=Σ M_qp α_q β_p`, the exact degree-one readout is

```text
h₁(u) = splitDot f 1 (a+u e) b
      = n(n-1)·A_r·(1+u)^(n-2).
```

The bridge normalization is therefore

```text
T^× = lim_(r→∞) [r²/(n(n-1))]·h₁(0)
    = lim_(r→∞) r²·A_r.
```

A formal `pairWeight` using only one canonical ordered tuple would omit the `n(n-1)` factor.

## 2. Exact vanishing on the full perturbation family

At `(a-e,b+t e)`, the unit coordinate of `a-e` is zero. On each supported tuple, the polynomial in
the split variable `z` is exactly

```text
G_(q,p,t)(z) = α_q·(1+z·β_p)·(z·t)^(n-2)
             = t^(n-2)·α_q·(z^(n-2)+β_p·z^(n-1)).
```

Thus

```text
J_i(a-e,b+t e)=0       for 0≤i≤n-3,
```

while the next two coefficients are

```text
J_(n-2) = n(n-1)·t^(n-2)·C_r,
J_(n-1) = n(n-1)·t^(n-2)·A_r,
```

where `C_r=Σ_q α_q·Σ_p M_qp`.

So the guaranteed vanishing range ends at `n-3`, **not** `n-2`. Order `n-2` additionally requires
`C_r=0`, and a larger order is impossible when `A_r≠0`. This off-by-one correction is also visible
from Lemma 2 applied to `h₀(u)=n(n-1)C_r(1+u)^(n-2)`.

For the current assembler's positive-gain range,

```text
R=⌊θ'n⌋ < n/4 ≤ n-3       (n≥5),
```

so the full required vanishing family holds. In particular, the concrete `n=5`, `R=1` case has
`J₀=J₁=0` for every `t`, and `h₁(u)=20A_r(1+u)^3`.

This proves that the algebraic factor/vanishing test can be passed, but the multiplicity comes from
padding, not from genuine Goldbach cancellation.

## 3. The error-size hypothesis destroys the gain

Since `e(1)=1`, the hypothesis

```text
‖e i‖ ≤ exp(H-P)
```

forces

```text
P≤H.
```

Let `Δ=θ'-θ`. In the current assembler range `0<Δ<1/4`, the per-degree Archimedean exponent is

```text
E = D+F+4+H-ΔP
  ≥ D+F+4+(1-Δ)H
  ≥ D+F+4+(3/4)H
  > 0.
```

Thus positive gain can consume at most the `H` contribution and can never offset the positive format
term `D+F+4`. No negative exponent is possible. The exact vanishing therefore supplies no saving
under `norm_splitDot_step`.

For the actual root format,

```text
D ≥ log N-log log N-log 2,
H ≥ (log N)/r,
```

so the numerical bound remains much larger than the required
`log|A_r|≤log N-2 log r+log ε`, even after dividing out the bridge normalization. The `n=5` example
cannot yield `|A_r|≤εN/r²`.

## 4. Jointly scaling the padding does not repair it

Scale both the original padding value and its perturbation by `λ≠0`. Then

```text
h₁(u)=n(n-1)·λ^(n-2)·A_r·(1+u)^(n-2),
```

and `he` permits `log|λ|≤H-P`. After undoing the `λ^(n-2)` normalization, the audited lower bound is

```text
nE-(n-2)log|λ|-log(n(n-1))
  ≥ n(D+F+4)+2H+((n-2)-nΔ)P-log(n(n-1)).
```

For `n≥5` and `Δ<1/4`, the coefficient `(n-2)-nΔ` is strictly positive. Shrinking `λ` therefore
worsens rather than repairs the normalized estimate. This is the same normalization mechanism as
MA3's Proposition 3, verified here directly for the pair-supported form.

## 5. Status

The concrete padding probe is **closed analytically**: it passes exact algebraic vanishing but cannot
produce the required Archimedean decay, and no normalization internal to that padding rescues it.

MA5.3's Branch 2 (`e(1)≠1` with nonzero `e(Q)` satisfying `B'=A_r`) is a different perturbation. Its
smallness still requires strong signed cancellation in `A_r` relative to `Σ_q|C_q|`; its numerical
evidence is not a proof. Different bridge encodings, non-pair-supported probes, and sharper estimates
also remain outside this no-go.

Nothing here proves `T^×=o(N)` or closes `answer.md` step 4. The exact algebraic identities and
budget inequalities are formalized in `ma4_root_degree.lean` (namespace `B1B1Port.MA6`), including
the ordered support count, `h₁(u)=n(n-1)A_r(1+u)^(n-2)`, the full perturbation coefficients and
vanishing range, the Archimedean no-gain exponent, the λ-normalization identity, and positivity of
`(n-2)-nΔ` for `n≥5`. The analytic no-go verdict is unchanged. No production module, trusted import
list, or platform catalogue was changed.

---

# MA6.1 — independent symbolic verification of the MA6 identities

**Milestone type:** symbolic computational verification of MA6's paper-level algebra. The test is a
`sympy` computation (`/tmp/opencode/ma6_verify.py`), exact radical arithmetic, not kernel-checked
and not Lean. No Type-II estimate is claimed. MA6 performs no machine check of its own closed
forms; this milestone recomputes each displayed identity brute-force from the definition of
`splitDot` — the degree-`j` Taylor coefficient of `F(a+t b)` with
`F(x)=Σ_i f(i)·∏_k x(i k)`, summed over every ordered tuple of the support — and compares against
the claimed closed form. Parameters: the MA5.1 set `r=2`, `Q={2,3}`, `P={5,7}`,
`M={(2,5):1,(2,7):−1,(3,5):2,(3,7):1}`, at `n=5` and `n=9`.

## 1. Results

All identities verified symbolically:

| MA6 claim | status |
|---|---|
| each `(q,p)` carries exactly `n(n−1)` ordered tuples | verified |
| `h₁(u) = n(n−1)·A_r·(1+u)^(n−2)` | verified at n=5, 9 |
| `J_i(a−e, b+t e) = 0` for `0≤i≤n−3` | verified |
| `J_(n−2) = n(n−1)·t^(n−2)·C_r`, `J_(n−1) = n(n−1)·t^(n−2)·A_r` | verified |
| the `z`-degree is `n−1` (coefficient range ends at `n−1`) | verified |
| bridge normalization `r²·h₁(0)/(n(n−1)) = r²·A_r` | verified |
| λ-scaled padding: `h₁` picks up `λ^(n−2)`; `J` family with `t→λt` | verified |
| §2 `n=5`, `R=1`: `J₀=J₁=0` for every `t`, `h₁(u)=20A_r(1+u)³` | verified |

The §2 off-by-one is confirmed concretely: at `n=5`, `C_r = 3(√3−1) ≠ 0`, so `J₃ ≠ 0` and the
guaranteed vanishing range really ends at `n−3`.

The §3/§4 budget arithmetic also verifies as exact identities:

```text
E-(D+F+4+3H/4) = (H-P)/4 + P(1/4-Δ)   (>=0 under P<=H, Δ<=1/4)
nE-(n-2)(H-P)  = n(D+F+4)+2H+((n-2)-nΔ)P
(n-2)-n/4      = (3n-8)/4 > 0         (n>=5)
```

so the padding probe's gain can consume at most `H`, the λ-shrinkage lower bound is exact, and
shrinking `λ` strictly worsens it for `n≥5`.

## 2. What this does and does not establish

* It upgrades MA6's paper-level algebra to **independently machine-checked identities** (still not
  Lean, not kernel-checked). No closed form, normalization, or budget inequality in MA6 was found
  wrong.
* It changes **no verdict**: MA6's no-go is analytic and `N`-independent. This test explores and
  relaxes no hypothesis. The remaining obstacles are unchanged: all-conjugates `TP`-cheapness,
  bridge/probe compatibility, the `2 log N` format-cost barrier, the uniform `r,N` diagonal, and
  MA5.3's Branch 2.
* The test covers one parameter set at two degrees; it is not a statement over all `M`, `e`,
  primes, or `r`.

No production module, trusted import list, or platform catalogue was changed.

---

# MA7 — corrected coefficient audit: Branch 2 with `R=1` remains open

**Milestone type:** corrected paper-level exact coefficient computation, independently audited. No
Lean work was performed at this stage, and no Type-II estimate is claimed. The initial MA7 claim of
an analytic Branch 2 closure used incorrect `J₀` and `J₁` coefficients and is **withdrawn**.

The valid parts are the degree-one readout, its root condition `A=B`, and the exclusion of `R≥2`
for nonzero `A`. Full `R=1` vanishing does **not** force `A=0`.

## 1. Branch 2 data and the valid root condition

Use the ordered pair-supported convention of MA6 and write

```text
A = A_r = Σ M_qp·α_q·β_p,
B = Σ M_qp·β_p·e(q),
δ = e(1) ≠ 1,
U = 1-δ ≠ 0.
```

The degree-one readout is

```text
h₁(u) = C·(1+uδ)^(n-2)·(A+uB),
```

with `C=n(n-1)` (or a different nonzero normalization for another ordered convention).

Positive gain requires `R=⌊θ'n⌋≥1`, and the intended budget forces `P>0`, so the full `hvan` family
is active. The necessary root condition `h₁(-1)=0` gives

```text
A=B.
```

After this identity,

```text
h₁(u)=C·A·(1+uδ)^(n-2)·(1+u).
```

If `A≠0`, the factor `(1+u)` occurs only once because `U≠0`. Hence `R≥2` is impossible. Branch 2 can
therefore have only `R=1`, and it must satisfy both `J₀=0` and `J₁=0` on the whole perturbed line.

## 2. Corrected coefficients on the perturbed line

For one supported ordered tuple, put `ε=e(q)`. The polynomial at `(a-e,b+t e)` is exactly

```text
G(z) = ((α_q-ε)+z·t·ε)·(1+z·β_p)·(U+z·t·δ)^(n-2).
```

Define the additional unweighted sums

```text
A₀ = Σ M_qp·α_q,
E₀ = Σ M_qp·e(q).
```

Expanding `G` through degree one in `z` and summing over the ordered tuples gives, with the common
normalization `C` included,

```text
J₀ = C·U^(n-2)·(A₀-E₀),

J₁ = C·U^(n-2)·(A-B)
     + C·t·U^(n-3)·[U·E₀+(n-2)·δ·(A₀-E₀)].
```

The `P` direction supplies the constant term `(A-B)`. The `Q` direction supplies `E₀`, **not** `B`,
because its linear `z`-term does not select the factor `β_p`. Likewise `J₀` sees `α_q-e(q)`, not
`β_p(α_q-e(q))`. These were the two errors in the initial MA7 formulas.

For `n≥5`, all displayed powers are nonnegative. The identities were checked symbolically and by an
independent algebraic audit.

## 3. What full `R=1` vanishing actually implies

Full vanishing gives successively

```text
A₀=E₀        from J₀=0,
E₀=0         from the surviving t-coefficient of J₁,
A=B          from the constant term of J₁, equivalently from h₁(-1)=0.
```

Thus the exact conditions are compactly

```text
A=B,   A₀=E₀=0.
```

They impose no vanishing condition on `A` or `B`. The initial inference `A=B ⇒ A=0` was therefore
false.

There are abstract algebraic counterexamples to that inference. Take one `q`, two `p` values with
weights `M=1,-1`, set `α_q=e(q)=s≠0`, and choose distinct `β₁,β₂`. Then

```text
A₀=E₀=0,
A=B=s·(β₁-β₂)≠0,
```

so all corrected `R=1` conditions hold with a nonzero target. This example concerns only the
polynomial algebra; it does not satisfy or refute the separate arithmetic size budget.

## 4. Corrected status

* **Branch 1 (`e(1)=1`):** MA6's analytic no-go is unaffected. Exact padding vanishing passes, but
  `P≤H` leaves a strictly positive Archimedean exponent, and joint padding rescaling does not repair
  it.
* **Branch 2 (`e(1)≠1`, `R≥2`):** impossible for nonzero `A`, by the valid affine-factor argument.
* **Branch 2 (`e(1)≠1`, `R=1`):** **reopened**. Its exact vanishing conditions are `A=B` and
  `A₀=E₀=0`; the proximity/size budget still has to be tested separately.

MA5.3's numerical Branch 2 `ρ` test is therefore not superseded by an analytic proof. It remains
finite-range numerical evidence only. The pair-supported `f=M` root-degree bridge is **not closed**
as initially claimed. No production module, trusted import list, or platform catalogue was changed.

---

# MA8 — character bilinear candidate: corrected audit and conditional `n=2` test

**Milestone type:** corrected paper-level derivation, independently audited, plus numerical checks at
accessible `N`. No Lean work was performed, and no Type-II estimate is claimed. The numbers below are
conditional heuristics, not proofs. The initial MA8 claim that the MA1 §5 character candidate is a
dead route is **withdrawn**: its format, perturbation, budget, logical, and integrality arguments all
required correction.

A conditional fixed-package compatibility statement survives at `n=2`. Neither the general-`n`
character candidate nor the assembler-independent route is closed by this milestone.

## 1. Exact candidate and bridge

Let `Φ=φ(N)` and define the signed character correlation

```text
S_N = Σ_χ χ(-1)·D_χ·conj(P_χ).
```

Take `I = Chars ⊕ {1}`, `a(χ)=D_χ`, `b(χ)=conj(P_χ)`, `a(1)=1`, and `b(1)=0`. On every ordered tuple
with exactly two equal `χ` coordinates and units elsewhere, the probe coefficient must carry the sign
`f(i)=χ(-1)`; support alone does not determine the bridge. On that support,

```text
splitPower n 1 a b i = 2·D_χ·conj(P_χ),
splitDot   f 1 a b   = n(n-1)·S_N,
```

with `n(n-1)=2·C(n,2)`. Coefficients in `{0,±1}` give `F=0`.

The exact unit-restricted identity from MA3 is

```text
S_N = Φ·T^×(N),
T_II(N) = T^×(N) + R_N,
R_N = O_η(N^η).
```

Thus the exact split-power bridge uses `T^×`, **not** `T_II`. For fixed `η<1`, `R_N=o(N)`, so the
error can be absorbed at the end of an asymptotic argument but cannot be dropped from finite-`N`
algebra.

## 2. Format cost alone does not force `n=2`

At the Archimedean place, `norm_splitDot_step` gives

```text
log|splitDot f 1 a b| ≤ n·(D+F+4+H-ΔP),
Δ = θ'-θ.
```

Consequently, obtaining `|T^×|≤εN` through the exact bridge requires the gain condition

```text
nΔP ≥ n(D+F+4+H) - log(n(n-1)·Φ·N·ε).
```

The initial MA8 comparison omitted `-nΔP`. Since no general upper bound on `P` is supplied, proximity
gain can pay a fixed format cost. Therefore format cost does not force `n=2`, and the initial
deduction `(n-2)log N≤log(n(n-1))` is invalid.

If one separately specializes to `n=2`, MA5 excludes positive gain when the **current assembler**
supplies `hvan`. Without the invalid format reduction, that says nothing about general `n≥3`.

## 3. Corrected perturbation and budget at `n=2`

Assume now a separately specialized `n=2` package with `P>0`, positive gain, the full `hvan` family,
and all hypotheses of `norm_splitDot_step`. The padding is empty and

```text
h₁(u) = 2·Σ_χ χ(-1)·(D_χ+u·e(χ))·conj(P_χ).
```

Thus `h₁(-1)=0` reads exactly

```text
Σ_χ χ(-1)·e(χ)·conj(P_χ) = S_N = Φ·T^×(N).
```

Put `ρ=‖e‖_∞` and `M=max_χ|P_χ|`. The triangle inequality over all `Φ` characters gives

```text
|S_N| ≤ ρ·Σ_χ|P_χ| ≤ ρ·Φ·M ≤ ρ·Φ·e^H,
```

and hence

```text
ρ ≥ |S_N|/(Φ·e^H) = |T^×|·e^(-H).
```

For arbitrary complex perturbations, the actual infimum subject to the single linear equation is
`|S_N|/Σ_χ|P_χ|`, by phase alignment. The initial MA8 expression `Φ|T_II|/M` is neither that minimum
nor a valid necessary lower bound.

The exact budget at `n=2` is

```text
ΔP ≥ D+F+4+H - (1/2)·log(2·Φ·N·ε).
```

At `n=2`, the assumption `Δ≤1/2` can be made without the assembler: degree-one eligibility permits
normalizing `θ` to `1/2`, and `θ'` can be capped effectively at `1`, since split-power coefficients
above degree `n` vanish automatically. This normalization must be stated explicitly. By contrast,
the current assembler cannot supply positive gain at `n=2` at all.

Using `P≥0` and `Δ≤1/2`, the budget implies

```text
exp(H-P) ≤ 2·Φ·N·ε·exp(-2D-2F-8-H).
```

Combining this with the corrected perturbation bound and cancelling `H` gives

```text
|S_N| ≤ 2·Φ²·N·ε·exp(-2D-2F-8)
      ≤ 2·N·ε·exp(-2F-8),
```

where the last step uses `exp D≥Φ+1≥Φ`. Equivalently,

```text
|T^×(N)| ≤ (2N/Φ)·ε·exp(-2F-8),
|T_II(N)| ≤ |R_N| + (2N/Φ)·ε·exp(-2F-8).
```

Compatibility of this fixed `n=2` package therefore requires

```text
ε ≥ Φ·|T^×(N)|·exp(2F+8)/(2N).
```

This replaces the initial MA8 bound, which was too strong by a factor of `N` under its own budget
convention.

## 4. Corrected numerical values and their logical scope

Using MA5.3's measured `|T^×|` and the corrected compatibility threshold with `F=0` gives:

| `N` | `\|T^×\|` | `φ(N)` | corrected required `ε` |
|---|---|---|---|
| 2000 | 1435.8 | 800 | ≥ 8.56·10⁵ |
| 8000 | 8195.4 | 3200 | ≥ 4.89·10⁶ |
| 20000 | 13618.9 | 8000 | ≥ 8.12·10⁶ |
| 50000 | 45038.9 | 20000 | ≥ 2.69·10⁷ |

These are conditional fixed-instance checks, not proofs and not exact lower bounds for `T_II`. They
do not contradict the asymptotic little-o target: that target asks, for each `ε`, for a statement
eventually in `N`, not for one fixed-`N` package to remain viable as `ε→0`.

More generally, the corrected calculation gives a conditional upper bound, not a self-contradiction.
To obtain a genuine route no-go, one would need an independent theorem forcing the prescribed probe,
full vanishing family, and budget to exist, together with an independent lower bound violating the
compatibility inequality at the same `N,ε`. MA8 supplies neither. In a proof by contradiction, such
an incompatibility could instead be the desired success step.

## 5. Integrality is unresolved, not disproved

Each nonzero individual term `log(p)·ζ`, with `ζ` a root of unity, is transcendental. A sum of such
terms need not be transcendental: it can cancel to an algebraic number. Thus the initial MA8 claim
that the aggregated `D_χ` and `conj(P_χ)` are transcendental, and hence fail `Atom.integral`, is
invalid.

There is also a type-level issue: the literal coordinates are complex numbers, whereas `Atom`
expects coordinates in `qbar`. No algebraic representative or integrality proof is currently
available. This is an unresolved hypothesis, not a proved obstruction. `norm_splitDot_step` itself
does not require integrality; integrality matters only when invoking the assembler's `Atom`
condition. The absence of one particular `q^(1/r)` repair does not rule out other algebraic
decompositions or encodings.

## 6. Corrected verdict and scope

The strongest defensible conclusion is:

> For the sign-normalized pair-supported character encoding at `n=2`, assuming positive gain, the
> full line-vanishing family, and the stated perturbation and budget hypotheses, one obtains the
> corrected `ε`-dependent upper bound above. An independent lower bound violating it would rule out
> that fixed vanishing/budget package.

The claims that format cost forces `n=2`, that the entire MA1 §5 character candidate is dead, and
that the finite-`N` numerics contradict the asymptotic target are all withdrawn. General degrees,
non-pair-supported probes, other polarizations, additional perturbation coordinates, approximate
vanishing, and genuinely different sources of higher-order vanishing remain outside this conditional
calculation. No production module, trusted import list, or platform catalogue was changed.

---

# MA8.1 — scope clarification: the prescribed-support closure is shortcut-only

**Milestone type:** status/scope clarification for the path-tree viewer, syncing `ATG.json` with
the corrected MA7/MA8 audit. No new mathematics, no Lean work, and no Type-II estimate is claimed.

## 1. What the MA2 §5 correction actually closes

MA2 §5 stands as written: `Multiplicity.assemblyStep` produces *some* functional nonzero on `Y`;
no theorem guarantees that its actual probe has MA1 §5's prescribed two-equal-character support.
The support therefore cannot be imposed on the generic assembler's output after the fact, and
MA1's "discharged" labels for nonvanishing and cheap-locus vanishing were generic assembler
statements, not independently discharged Goldbach obligations.

What is closed is exactly this **prescription shortcut**: "take the generic assembler's output and
declare it to have the prescribed support." In the path tree this is the node `prescribed-support`,
whose `dead` status applies to the shortcut only.

## 2. What is not closed

The character candidate itself is **not** dead: MA8 §6 withdraws the initial candidate-closure
claim (its format, perturbation, budget, logical, and integrality arguments all required
correction). The route to a probe carrying the required two-equal-character support with sign
`f(i)=χ(-1)` remains open through the two paths MA2 §5 itself lists:

1. **Probe compatibility** — prove that the assembler's actual probe is compatible with the
   sign-normalized character bridge (tree node `probe-compatibility`, pending).
2. **Specialized assembly theorem** — prove a variant of `assemblyStep` producing a probe with the
   required format and bridge support (tree node `specialized-assembly`, pending).

The corrected MA8 conditional `n=2` compatibility bound constrains a fixed vanishing/budget
package; it does not close either path, general `n≥3`, or the assembler-independent route.

## 3. Viewer sync

`ATG.json` node `prescribed-support` is relabeled "Shortcut: prescribe two-equal-character support
on the generic assembler (MA2 correction)" with tags `correction`, `shortcut-only`; its summary
names the two pending paths explicitly. A scope note is added at the end of MA2 §5. No status of
any other node changes: the candidate (`bilinear-candidate`), the bridge (`bilinear-bridge`),
general degrees (`general-degrees`), and both open paths remain pending, and corrected MA7's
reopened Branch 2 `R=1` package remains pending.

No production module, trusted import list, or platform catalogue was changed.

---

# MA9 — the prescribed two-equal-character support caps the vanishing order at 2

**Milestone type:** paper-level exact coefficient computation plus a numerical check at accessible
`N`, re-derived against the corrected MA7/MA8/MA8.1. No Lean work was performed, and no Type-II
estimate is claimed. The numbers below are conditional heuristics, not proofs. Scripts:
`research/b1b1-port/ma9_support.py` (collapse and cap, brute-force checked) and
`research/b1b1-port/ma9_retry.py` (everything below).

This milestone answers the question MA2 §5 left open: what does a probe with MA1 §5's prescribed
two-equal-character support actually do to the `Tensor/Dual` multiplicity mechanism? The answer is
that it caps the order of vanishing at 2, which removes the mechanism.

## 1. Setup, taken from corrected MA8 §1

```text
I = Chars ⊕ {u},  a(χ)=D_χ,  b(χ)=conj(P_χ),  a(u)=1,  b(u)=0
S     = { w : exactly two coordinates equal a common χ ∈ Chars,
              the other n−2 coordinates equal u }
S_χ   = the class of χ,        f(w) = χ(−1) on S_χ
F_χ   = Σ_{w∈S_χ} f(w) = C(n,2)·χ(−1)                     (sign-twisted, not constant)
splitDot f 1 a b = 2·Σ_χ F_χ·D_χ·conj(P_χ) = n(n−1)·S_N
S_N = Φ·T^×(N),   T_II = T^× + R_N,   R_N = O_η(N^η)
```

`|S_χ| = C(n,2)`: both positions carry the *same* character, so a tuple is fixed by the 2-element
set of positions. MA6's ordered pair support has the two positions carrying *different* values and
therefore counts `n(n−1)`. With `f ≡ χ(−1)` on `S_χ` this gives
`splitDot f 1 a b = 2·C(n,2)·Φ·T^×(N)`, since `2·C(n,2) = n(n−1)`. Because
`T^×(N)=rawTypeII N−R_N`, MA1 §5's literal raw-Type-II `hbridge` holds exactly only when `R_N=0`;
MA10 gives the kernel-checked failure at `N=12`.

## 2. The collapse

On `S_χ` the product `∏_k (a(w_k) + t·b(w_k))` is `(a(χ)+t·b(χ))²·(a(u)+t·b(u))^(n−2)`,
independent of which two positions carry `χ`. Hence

```text
Σ_j splitDot f j A B · t^j  =  (A(u) + t·B(u))^(n−2) · G_{A,B}(t)
G_{A,B}(t) = Σ_χ F_χ·(A(χ) + t·B(χ))² ,     deg G ≤ 2
```

Brute-force checked against the definition of `splitPower`/`splitDot` at `n = 2,3,4,5,6` for every
`j`, with `|S_χ| = 1,3,6,10,15`. **The entire `PairVanishes` structure factors through a
quadratic.**

## 3. The order cap

```text
ord₀ P  =  ord₀ G  +  ord₀ (A(u)+t·B(u))^(n−2)
```

so:

| condition | `ord₀ P` | consequence |
|---|---|---|
| `A(u) ≠ 0` | `= ord₀ G ≤ 2` | `PairVanishes f θ A B` ⟹ `θ·n < 2` |
| `n = 2` (padding factor is `1`) | `= ord₀ G ≤ 2` | `PairVanishes f θ A B` ⟹ `θ·n < 2` |
| `n ≥ 3`, `A(u) = 0`, `B(u) ≠ 0` | `≥ n−2` | uncapped |
| `A(u) = B(u) = 0` | `∞` | `PairVanishes` holds trivially |

The framework's whole content is vanishing to order `θ·n`. The prescribed support caps it at **2**
unless the base point's padding coordinate is exactly zero.

## 4. Branch A — capped, and the framework is inert

Applies when `n = 2`, or `n ≥ 3` with `e(u) ≠ 1`, since `(a−e)(u) = 1 − e(u)`.

`G_0` is not identically zero. Its `t²`-coefficient is

```text
Σ_χ F_χ·b(χ)² = C(n,2)·conj(Q),     Q := Σ_χ χ(−1)·P_χ²
Q = φ(N)·Σ_{X<s,t<N, st ≡ −1 (N)} Λ(s)·Λ(t)
```

measured nonzero at every tested `N`:

| `N` | `φ(N)` | `#pairs` | `Q` |
|---|---|---|---|
| 2000 | 800 | 28 | `1.080·10⁶` |
| 8000 | 3200 | 60 | `1.408·10⁷` |
| 20000 | 8000 | 126 | `9.167·10⁷` |
| 50000 | 20000 | 288 | `6.327·10⁸` |

So `θ'·n < 2`. With the `j = 1` read requiring `θ·n ≥ 1` and a gain requiring `θ ≤ θ'`, the gain
satisfies `(θ'−θ)·n < 1`, and `hvan` reduces to exactly three linear conditions:

```text
Σ_χ χ(−1)·(a−e)(χ)²          = 0
Σ_χ χ(−1)·(a−e)(χ)·b(χ)      = 0
Σ_χ χ(−1)·(a−e)(χ)·e(χ)      = 0
```

The middle one gives `S_N = Σ_χ χ(−1)·e(χ)·conj(P_χ)`, hence `|T^×(N)| ≤ ‖e‖_∞·max_χ|P_χ|` — the
corrected MA8 §3 perturbation bound. Comparing this direct triangle inequality with
`norm_splitDot_step`, the framework's exponent exceeds it by

```text
n·(D+F+4) + (n−1)·H − log(n(n−1)·Φ·M) + P·(1 − (θ'−θ)·n)  >  0
```

with `M = max_χ|P_χ|`. Measured gap, in log units, at the most favourable `P → 0`,
`(θ'−θ)·n → 1`:

| `N` | `n=2` | `n=3` | `n=5` |
|---|---|---|---|
| 2000 | `+13.99` | `+30.49` | `+64.46` |
| 8000 | `+15.38` | `+34.64` | `+74.17` |
| 20000 | `+16.29` | `+37.39` | `+80.57` |
| 50000 | `+17.21` | `+40.14` | `+87.00` |

**So in Branch A the framework's estimate is strictly weaker than a direct triangle inequality that
the same single orthogonality condition already gives.** `PairVanishes` is used only at `j = 1`, as
one linear condition; the multiplicity contributes nothing.

## 5. Branch B — the budget is impossible

Applies when `n ≥ 3` and `e(u) = 1`. Then `‖e‖_∞ ≥ 1`, so `exp(H−P) ≥ 1` and `P ≤ H`. The padding
buys at most `θ' < 1` (from `ord₀ P = n−2+ord₀ G ≤ n`), and `θ ≥ 1/n`, so

```text
exponent  >  n·(D+F+4) + H
log ε     >  n·(D+F+4) + H − log(n(n−1)·Φ·N)
```

using `D ≥ log(φ(N)+1)` and `H ≥ log max_χ|P_χ| ≥ log P_{χ₀}`. Measured minimum admissible `ε`:

| `N` | `n=3` | `n=4` | `n=5` |
|---|---|---|---|
| 2000 | `8.7·10⁹` | `1.9·10¹⁴` | `5.0·10¹⁸` |
| 8000 | `1.4·10¹¹` | `1.2·10¹⁶` | `1.3·10²¹` |
| 20000 | `8.6·10¹¹` | `1.9·10¹⁷` | `5.0·10²²` |
| 50000 | `5.4·10¹²` | `3.0·10¹⁸` | `1.9·10²⁴` |

This uses the *weaker* `θ' < 1`; the assembler's `θ' ≤ 1/2` makes it worse. The little-o target needs
`ε` arbitrarily small. **Branch B is dead for every `n ≥ 3` and `ε < 1`.**

## 6. The nonvanishing obligation carries no Goldbach information

`IsTarget.zero_or_one` (`Tensor/Robust/Spec.lean:84`) forces the target to be `0/1`-valued. With the
identity lift,

```text
splitDot f 0 Y Y = C(n,2)·Y(u)^(n−2)·Σ_{χ ∈ supp Y} χ(−1)
nonzero  ⟺  Y(u) ≠ 0  ∧  Σ_{χ ∈ supp Y} χ(−1) ≠ 0
```

Under the prescribed support the assembler's nonvanishing is a statement about the target indicator
only. This confirms MA2 §1, MA2 §5 and MA8.1 independently.

## 7. Scope and caveats

* **What this proves.** If a probe with the prescribed two-equal-character support exists, then
  either its vanishing order is capped at 2 — and `norm_splitDot_step` is strictly weaker than a
  direct triangle inequality — or the base point's padding coordinate must be exactly zero, and the
  budget then needs `ε ≳ 10⁹ … 10²⁴`. In neither case can the framework's `θ·n`-order vanishing be
  the source of the estimate.
* **What this does not prove.** It does not close `probe-compatibility` or `specialized-assembly`
  (MA8.1), and it does not show that no such probe exists. It is a statement about the *combination*
  of prescribed support with the multiplicity mechanism, not about either path separately.
* **Relation to corrected MA7.** MA7's reopened Branch 2 concerns the root bridge with two positions
  carrying *different* values (`n(n−1)` ordered tuples, readout `C·(1+uδ)^(n−2)·(A+uB)`). MA9's
  support has both positions carrying the same character (`C(n,2)` tuples, a quadratic readout), so
  MA7's correction does not bear on it and MA9 does not bear on MA7's `R=1` package.
* **Branch A is not a contradiction.** It yields the conditional bound
  `|T^×(N)| ≤ ε·K(N,n)` with `K ≪ 1`. Per corrected MA8 §4 the target's quantifier order is
  `∀ε ∃N₀ ∀N ≥ N₀`, so no fixed-`N` package may be driven to `ε → 0`. An earlier draft of this
  milestone claimed `T_II(N) = 0` follows; that inference is invalid and is not made here.
* **Integrality is not addressed.** Corrected MA8 §5 withdrew the transcendence argument for `D_χ`
  and `conj(P_χ)`; MA9 does not use it.
* **Superseded script.** `research/b1b1-port/ma9_budget.py` was written before the MA8 correction
  and still encodes the withdrawn constant-`F` assumption and the invalid `T_II(N) = 0` conclusion.
  It is superseded by `ma9_retry.py`; its Branch A section should not be relied on.

No production module, trusted import list, or platform catalogue was changed.

---

# MA10 — the sign-normalized character bilinear bridge identity: proved; MA1 §5's literal form refuted

**Milestone type:** Lean formalization of the exact bridge identity
(`research/b1b1-port/ma10_bridge.lean`, namespace `B1B1Port.MA10`), with an independent numerical
cross-check (`ma10_bridge_check.py`, `ma10_family_check.py`). No Type-II estimate is claimed, and no
other obligation of MA1 §5 is discharged.

This closes the path-tree node `bilinear-bridge` (MA1 §5 · MA8 §1), previously recorded as
"paper-level exact; not formalized".

## 1. The statement, as formalized

With `X = N/2`, an arbitrary cutoff `U`, `I = Chars ⊕ {1}`, `a(χ) = D_χ`, `b(χ) = conj P_χ`,
`a(1) = 1`, `b(1) = 0`, and the probe `f = χ(−1)` on the tuples with exactly two equal character
coordinates and units elsewhere:

```text
D_χ  = Σ_{m,n>U, 2mn<N} a_m·Λ(n)·χ(mn)
P_χ  = Σ_{N/2<s<N} Λ(s)·χ(s)
T^×  = Σ_{m,n>U, 2mn<N, (N−mn,N)=1} a_m·Λ(n)·Λ(N−mn)
R_N  = Σ_{m,n>U, 2mn<N, (N−mn,N)>1} a_m·Λ(n)·Λ(N−mn)
```

`splitPower` / `splitDot` are the port's `B1B1Port.MA4` definitions and `rawTypeII` /
`truncatedMoebius` are `B1B1Port.ATGTypeII` definitions; the file imports both.

## 2. What is proved

| declaration | content |
|---|---|
| `support_iff`, `signProbe_signTuple`, `signProbe_eq_zero_of_not_support` | the probe's support is exactly the prescribed one, with value `χ(−1)` |
| `splitPower_one_bridge` | on a support tuple, `splitPower n 1 a b = 2·D_χ·conj P_χ` |
| `splitDot_signProbe_one` | `splitDot f 1 a b = n(n−1)·Σ_χ χ(−1)·a(χ)·b(χ)`, over any commutative ring |
| `sum_chars_bridge` | `Σ_χ χ(−1)·D_χ·conj(P_χ) = φ(N)·T^×(N)` |
| `sign_normalized_bridge` | `splitDot f 1 a b = n(n−1)·φ(N)·T^×(N)` for every `N > 1`, every `U`, every `n` |
| `sign_normalized_bridge_choose` | the MA1 §5 form, with `2·C(n,2)` in place of `n(n−1)` |
| `sign_normalized_bridge_rawTypeII` | the same at the cutoff of `rawTypeII`, with `T^× = rawTypeII − R_N` |
| `signProbe_charSign_mem` | the coefficients lie in `{0, ±1}`, so `F = 0` |

The proof of `sum_chars_bridge` uses `conj(χ(s)) = χ(s⁻¹)` and Dirichlet orthogonality
`Σ_χ χ(x) = φ(N)·[x = 1]`; the range conditions `2mn < N` and `N/2 < s < N` force `s + mn = N`, and
non-units contribute `0`.

## 3. MA1 §5's literal `hbridge` is false

`rawTypeII N = T^×(N) + R_N` is proved (`rawTypeII_eq_unit_add_nonUnit`), and at `N = 12`

```text
nonUnitTypeII_twelve   : R_12 = −(log 2)²
unitTypeII_twelve      : T^×(12) = 0
rawTypeII_twelve       : rawTypeII 12 = −(log 2)²
ma1_hbridge_false_twelve :
    splitDot f 1 a b ≠ 2·C(n,2)·φ(12)·rawTypeII 12        for every n ≥ 2
```

So MA1 §5's `hbridge` cannot hold as an exact identity for the prescribed legs. The exact bridge uses
`T^×`, exactly as corrected MA8 §1 states. `R_N ≠ 0` at `N=12` and at many numerically tested values,
but `R_50000=0` exactly (there are no contributing nonunit reflected terms). Thus nonzero corrections
are not confined to the smallest example, but they do not occur at every tested `N`.

## 4. Verification

Lean 4.36.0 / Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, 0 `sorry`. The eleven theorems
whose axioms are printed at the end of the file depend only on
`[propext, Classical.choice, Quot.sound]`. The file imports `atg_type_ii` and `ma4_root_degree`, so
those two must be built to `.olean` first; the commands are in the file header.

## 5. Independent numerical cross-check

`ma10_bridge_check.py` builds every Dirichlet character mod `N`, computes `D_χ`, `P_χ` and `S_N`
directly, and evaluates `splitDot` by brute force from the definition of `splitPower`.

| `N` | `rawTypeII` | `T^×` | `R_N` | MA8 §4 `\|T^×\|` |
|---|---|---|---|---|
| 12 | −0.480453 | 0 | −0.480453 | |
| 100 | −52.972617 | −52.492164 | −0.480453 | |
| 2000 | −1436.270971 | −1435.790518 | −0.480453 | 1435.8 |
| 8000 | −8195.912263 | −8195.431810 | −0.480453 | 8195.4 |
| 20000 | −13614.205442 | −13618.905570 | 4.700128 | 13618.9 |
| 50000 | −45038.878779 | −45038.878779 | 0.000000 | 45038.9 |

`S_N = φ(N)·T^×(N)` holds to at most `3·10^(−16)` relative error for every tested `N ≤ 2000`, and the
brute-force `splitDot` matches `n(n−1)·φ(N)·T^×(N)` for `n = 2, 3, 4, 5` to at most `10^(−14)`
relative error.

For `N = p(p+q²)` with odd primes `p,q`, `q < √p`, and `q > U`, the `p²` term alone contributes
`−(log p)² − 2·log p·log q` to `R_N`; other reflected prime powers can add terms of either sign.
The first three tested instances satisfy `q > U`; the last two have `q < U` and test only the nonzero
total, not this conditional three-term formula. `ma10_family_check.py` sums all contributions by
divisor enumeration without `O(N)` sieve arrays; the five instances tested, up to `N ≈ 1.7·10¹²`,
all have `R_N ≠ 0`.

## 6. Scope and caveats

* Only the bridge identity is settled. Obligations (1), (2) and (4) of MA1 §5 remain open; MA9's
  order cap, the integrality question and `TP`-cheapness are untouched.
* `R_N = O_η(N^η)` is not formalized; it is the standard divisor-count estimate.
* The refutation of the literal MA1 §5 form is kernel-checked at `N = 12`. The numerical evidence
  shows `R_N ≠ 0` at many tested values and at all five tested members of the auxiliary family, but
  `R_50000=0`; no infinite family is proved.
* `bilinear-candidate` stays `pending`: a verified bridge does not produce a compatible probe, and
  MA9's cap on the prescribed support is unaffected.
* No production module, trusted import list, or platform catalogue was changed.

---

# MA11 — initial uniform-threshold/budget disproof (superseded by MA11.1)

> **Correction notice.** The kernel-checked compression lemmas and the arithmetic lemma
> `budget_absurd` remain valid. The broad claim that the general uniformity obligation is false, the
> claim that no admissible copy number exists, and the displayed `max` budget inequality are
> withdrawn. MA11.1 below gives the corrected two-lemma split and the surviving conditional budget
> obstruction.

**Milestone type:** source audit of the `∀ᶠ n` chain inside the library's assembler, a
kernel-checked threshold lower bound and a kernel-checked budget inequality in the port
(`research/b1b1-port/ma11_uniform_threshold.lean`, namespace `B1B1Port.MA11`, 0 `sorry`,
axioms `[propext, Classical.choice, Quot.sound]`), and paper-level consequences. No Type-II
estimate is claimed. Script: `research/b1b1-port/ma11_uniform_threshold.py`.

This milestone answers the obligation left open in MA2 §6.4 and `ATG.block.md` §6 — *uniform
eventual thresholds as the character format varies with `N`*. **The obligation is false**, and it
is false without assuming anything about the Goldbach atom, the cheapness of the character
format, or `TP`.

The obstruction has two independent limbs. The **threshold limb** (§2) is the direct answer to
the question asked: the copy-number threshold of the library's assembler is bounded below by a
quantity proportional to the format cardinality, which is `φ(N)+1` for the character format. The
**budget limb** (§3) is independent of the threshold and closes the route at every copy number
the assembler can use.

## 1. Where the assembler's `∀ᶠ n` comes from

`Multiplicity.assemblyStep` (`Dual/Multiplicity.lean:533`) proves the class field
`Multiplicity.lift` (`Dual/Spec.lean:56-71`), whose quantifier order is

```text
∀ {I X L E Y w B h g d θ} (hypotheses),  ∀ᶠ n in atTop,  ∃ f, …
```

so the setup — raw format `I`, layout `L`, lift `E`, target `Y`, price `w`, parameters
`B h g d θ` — is fixed first and the threshold is existentially quantified inside. The proof chain
is entirely `filter_upwards`:

| step | file:line | eventual input |
|---|---|---|
| `Multiplicity.assemblyStep` | `Dual/Multiplicity.lean:533` | `eventually_probe` |
| `eventually_probe` | `Dual/Multiplicity.lean:366` | `far`, `eventually_gt_atTop 0` |
| `far` | `Dual/Multiplicity.lean:247` | `RobustPrice.obstruction`, `eventually_extract`, `eventually_ge_atTop 1` |
| `eventually_extract` | `Dual/Multiplicity.lean:195` | `eventually_tp_span (S := Plane) (I := X)` at rate `g/4` |
| `eventually_tp_span` | `Dual/Symmetric.lean:148` | `eventually_compress (I := I) (K := ℂ)` at rate `ε/(w+1)` |
| `eventually_compress` | `Dual/Symmetric.lean:128` | `eventually_poly_le (Nat.card I)` at the same rate |

Two consequences, both read directly off the source.

1. **The compression alphabet is `X`, not `I`.** `eventually_extract` calls
   `eventually_tp_span` with `(I := X)`, so the span compression happens in the space of tensors
   over the *layout* index type `X` (the codomain of the lift). With the identity lift used by
   `Multiplicity.exists_sep` (`Dual/Spec.lean:73`), `X = I`.
2. **The rate fed to the compression step is `g/404`.** `eventually_extract` uses `ε = g/4` and
   `Width L.supp 100`, and `eventually_tp_span` divides by `w+1 = 101`.

So the assembler's threshold is at least the threshold of `eventually_compress` at
`(I := X, ε := g/404)`.

There is a second, geometric `∀ᶠ n` source, `RobustPrice.obstruction`, whose threshold depends on
the wire layout and target. It is not quantified here; the compression step alone is enough.

## 2. The threshold is bounded below by the format cardinality

The library's span-compression conclusion at copy number `n`, rate `ε`, for an alphabet `I` and a
field `K`, is: *for every symmetric family `A ⊆ (Fin n → I) → K` and every
`U ∈ span A`, there are `k`, `T : Fin k → …` with `T i ∈ A` and `c : Fin k → K` such that
`bits (Fin k) ≤ ε·n` and `U = ∑ i, c i • T i`*, where `bits (Fin k) = logb 2 k`, i.e. `k ≤ 2^(εn)`.

**Theorem MA11.1 [K-port].** If that conclusion holds at `(n, ε)`, then

```text
C(card I, n)  ≤  2^(ε·n).
```

*Proof.* For each `n`-element subset `S ⊆ I`, let `setInd S` be the indicator of the words of
length `n` whose image is exactly `S`. These tensors are symmetric, and they are linearly
independent: evaluating a linear relation at a word with image `S` isolates the `S`-coefficient.
Their sum `U = ∑_S setInd S` lies in the span of the family `A = {setInd S}`, and by linear
independence it cannot be written as a combination of fewer than `C(card I, n)` members of `A`.
Hence `2^(εn) ≥ C(card I, n)`. ∎

**Theorem MA11.2 [K-port].** If `ε ≤ 1`, the conclusion fails at every `n` with
`2 ≤ n ≤ card I / 2`. Hence any threshold `n₀(I, ε)` of the library's span-compression step
satisfies `n₀ > card I / 2` for `ε ≤ 1`.

*Proof.* `C(card I, n) ≥ C(2n, n) > 2^n ≥ 2^(εn)` for `2 ≤ n ≤ card I / 2` and `ε ≤ 1`, where
`C(2n,n) > 2^n` is Vandermonde (`C(2n,n) = ∑_i C(n,i)² > ∑_i C(n,i) = 2^n` for `n ≥ 2`). ∎

Both statements are formalized in `ma11_uniform_threshold.lean`
(`compress_requires_choose_le`, `not_compressHolds_of_small`), with the linear-independence lemma
`setInd_linearIndependent`. The file restates `IsSymmetric` and `bits` so that nothing is imported
across the two toolchains.

For general `ε` the same argument gives `n₀(I, ε) ≥ card I / 2^(ε+1)`: for `n ≤ card I / 2`,
`C(card I, n) ≥ (card I / (2n))^n`, so the conclusion forces `n ≥ card I / 2^(ε+1)`.

### Consequence for the character format

With the identity lift and the sign-normalized character bridge of MA8 §1 / MA10,
`X = I = Chars(N) ⊕ {1}`, so `card X = φ(N)+1`. Therefore

```text
n₀(N)  ≥  (φ(N)+1) / 2^(1 + g/404).
```

For any price gap `g < 404·(log₂(φ(N)+1) − log₂ 10)` this exceeds `5`, so the assembler cannot be
run at any copy number in its own positive-gain range (MA5 §2: `n ≥ 5`). The measured thresholds
are far larger than the bound:

| `N` | `φ(N)+1` | `g` | `ε = g/404` | `n₀(N)` (computed) | `(φ+1)/2^(1+ε)` |
|---|---|---|---|---|---|
| 1000 | 401 | 404 | 1.000 | 1353 | 100 |
| 8000 | 3201 | 404 | 1.000 | 10881 | 800 |
| 20000 | 8001 | 404 | 1.000 | 27216 | 2000 |
| 50000 | 20001 | 404 | 1.000 | 68057 | 5000 |
| 50000 | 20001 | 360 | 0.891 | 81569 | 5394 |

The computed column is the least `n` with `C(n+card X−1, card X−1) ≤ 2^(εn)`, i.e. the exact
threshold of the compression statement, not of its proof.

**So the threshold is not uniform in `N`; it grows at least linearly in `φ(N)`.** This is a
statement about the library's span-compression step as stated, so it applies to any assembler
proof that goes through it.

## 3. The budget limb: the framework's estimate is vacuous at every `n ≥ 4`

Independently of the threshold, the Archimedean estimate cannot be made to deliver the target for
the character bridge, at any copy number `n ≥ 4`, at any `N`, and for any `ε ≤ 1`.

Setup, from MA8 §1 and MA10 (the bridge is kernel-checked):

```text
I = Chars(N) ⊕ {u},  a(χ) = D_χ,  b(χ) = conj P_χ,  a(u) = 1,  b(u) = 0
f = signProbe,  |f| ≤ 1,  splitDot f 1 a b = n(n−1)·φ(N)·T^×(N)
```

Hypotheses of `norm_splitDot_step` (`Dual/SplitPowerLocal.lean:98`) at the Archimedean place
(`c = 1`), read at `j = 1`:

```text
card I ≤ exp D,  |f i| ≤ exp (F·n),  ‖a i‖ ≤ exp H,  ‖b i‖ ≤ exp H,  0 ≤ P,
‖e i‖ ≤ exp (H − P),  0 < P → ∀ t, PairVanishes f θ' (a − e) (b + t·e),  1 ≤ θ·n.
```

so `|splitDot f 1 a b| ≤ exp(n·(D + F + 4 + H − ΔP))`, `Δ = θ' − θ`.

**The necessary condition on `P`.** Since `θ' > θ ≥ 1/n`, the vanishing family at `t = 0`
contains the degree-one coefficient:

```text
splitDot f 1 (a−e) b
  = n(n−1)·(1 − e(u))^(n−2)·Σ_χ χ(−1)·(D_χ − e(χ))·conj P_χ  =  0.
```

* **Branch A** (`n = 2`, or `n ≥ 3` with `e(u) ≠ 1`): the prefactor is nonzero, so
  `S_N = Σ_χ χ(−1)·e(χ)·conj P_χ` and therefore
  `exp(H−P) ≥ ‖e‖_∞ ≥ |S_N| / Σ_χ|P_χ| ≥ |T^×| / e^H`, i.e. `P ≤ 2H − log|T^×|`.
* **Branch B** (`n ≥ 3`, `e(u) = 1`): `‖e‖_∞ ≥ 1`, so `P ≤ H`.

With `D ≥ log(φ(N)+1)`, `F ≥ 0`, `H ≥ 0` and `Δ ≤ 1/2`, both branches (and the case `P = 0`) give

```text
n(n−1)·φ(N)·|T^×|  ≤  exp(n·(log(φ(N)+1) + 4)) · max(1, |T^×|^(nΔ)).
```

Solving this inequality in the unknown `|T^×|`: for `|T^×| ≤ 1` it gives
`|T^×| ≤ exp(n(log(φ(N)+1)+4))/(n(n−1)φ(N))`; for `|T^×| ≥ 1` and `nΔ < 1` it gives
`|T^×| ≤ [exp(n(log(φ(N)+1)+4)) / (n(n−1)φ(N))]^(1/(1−nΔ))`; and for `|T^×| ≥ 1` and `nΔ ≥ 1` it
gives only a *lower* bound on `|T^×|`, i.e. no upper bound at all. In the two cases where an upper
bound exists it is at least `exp(n(log(φ(N)+1)+4))/(n(n−1)φ(N))`, so the framework can deliver
`|T^×| ≤ ε·N` only if

```text
n·(log(φ(N)+1) + 4)  ≤  log ε + log N + log(n(n−1)) + log φ(N).          (★)
```

**Theorem MA11.3 [K-port, arithmetic].** Using `φ(N)² ≥ N/2`, the inequality (★) is impossible for
`n ≥ 4`, `ε ≤ 1` and `N ≥ 1`. Consequently the framework's *upper* bound on `log|T^×|` is at
least `3·log φ(N) + 13`, while the trivial triangle-inequality bound is `log N + 2·log log N`:
the estimate is weaker than the trivial bound at every `n ≥ 4`. ∎

The formal statement is `budget_absurd` in `ma11_uniform_threshold.lean`. The bound
`φ(N)² ≥ N/2` is the elementary divisor estimate (`(p−1)² ≥ p` for `p ≥ 3`, and `p^(2a−2)(p−1)² ≥
p^a` for `a ≥ 2`); it is taken as a hypothesis, not formalized here.

Measured, at the most favourable `Δ = 0`, `F = H = 0`:

| `N` | `φ(N)` | `log ε_min(4)` | `log ε_min(5)` | `log ε_min(6)` |
|---|---|---|---|---|
| 12 | 4 | 16.08 | 21.18 | 26.38 |
| 100 | 40 | 20.08 | 27.28 | 34.59 |
| 2000 | 800 | 25.97 | 36.15 | 46.43 |
| 50000 | 20000 | 32.41 | 45.80 | 59.30 |

Every entry is positive, i.e. the framework can only reach `ε > 1`. This sharpens MA9 §4–§5: MA9
established the same phenomenon in Branch B (measured) and observed in Branch A that the
framework is weaker than the direct triangle inequality; MA11.3 is the unconditional statement for
both branches and every `n ≥ 4`, with no numerical input.

## 4. Verdict on the obligation

**The obligation is false.** In the library's framework with the character bridge:

1. **No uniform threshold exists.** The threshold of the assembler is at least
   `card X / 2^(1+g/404)`, and `card X = φ(N)+1 → ∞` (MA11.1–MA11.2, kernel-checked).
2. **No admissible copy number exists at any `N`.** The framework's Archimedean estimate cannot
   deliver `|T^×| ≤ εN` for `n ≥ 4` and `ε ≤ 1` (MA11.3, kernel-checked arithmetic), while the
   assembler's positive-gain range is `n ≥ 5` (MA5 §2, from `θ' < 1/4` and `θ ≥ 1/n`).
3. The two obstructions are logically independent: (1) is about the proof's threshold and (2) is
   about the estimate's right-hand side. Removing the threshold problem (e.g. by a huge price gap
   `g`) does not remove (2), and removing (2) would not make (1) uniform.

So MA2 §6.4's "the eventual threshold and all price estimates must be controlled accordingly"
cannot be satisfied: the threshold grows with the character alphabet, and at every copy number
where the assembler could apply, the price estimate is weaker than the trivial bound.

## 5. Scope and caveats

* **What is kernel-checked.** MA11.1, MA11.2 and the arithmetic of MA11.3, in
  `ma11_uniform_threshold.lean` (0 `sorry`, three standard axioms). The definitions of
  `IsSymmetric`, `bits` and the compression conclusion are restated in the port; nothing is
  imported from `openai/math`.
* **What is paper-level.** The `∀ᶠ n` chain of §1 (read off the library source, not compiled
  against the port's toolchain); the Branch A / Branch B computation of the `P` bound (the same
  exact coefficient computation as MA8 §3 and MA9 §4, not re-formalized here); and the reduction
  of the framework estimate to (★).
* **The threshold bound is evadable; the budget bound is not.** The threshold is governed by
  `card X`, the format *after* the lift, so a lift onto a bounded index type would restore
  uniformity. The budget bound is governed by `card I`, the format on which `f`, `a`, `b`, `e`
  live, and `norm_splitDot_step` charges `D ≥ log(card I)` for it; no lift changes that. The
  bridge needs `card I ≥ φ(N)+1` (or `≥ card P ≈ N/(2 log N)` for the prime format of MA4), so
  `card I → ∞` in every bridge considered in MA4–MA10.
* **The threshold statement is about the library's `eventually_compress` as stated.** A different
  assembler that priced the symmetric span by another method could have a smaller threshold. The
  budget obstruction does not depend on the proof method.
* **Not addressed.** `TP`-cheapness of the character atom, all-conjugates house bounds, the
  `IsTarget` representation, integrality, and the principal-character main term remain exactly as
  open as before. Nothing here says anything about `T_II(N)` itself; only about this route to it.
* No production module, trusted import list, or platform catalogue was changed.

---

# MA11.1 — correction: split compression nonuniformity from general assembler uniformity

**Milestone type:** mathematical audit and status correction of MA11. No new Lean declarations and no
Type-II estimate are claimed. The two independent source/mathematics audits agree with this split.
This section supersedes MA11's headline, §2's claim about the whole positive-gain range, §3's
`max`-inequality reduction, and §4's broad verdict. The valid kernel-checked declarations are
unchanged.

## 1. Lemma MA11-A — the current compression statement has no uniform threshold

**Status: the uniform-threshold claim is disproved; this exact shortcut is dead.**

For the library's `eventually_compress`, MA11's `setInd` construction correctly proves that its
conclusion at `(n,ε)` forces

```text
C(card I,n) ≤ 2^(εn).
```

The distinct-letter indicators are symmetric and linearly independent, and every one must occur in
any representation of their sum. For `ε≤1`, compression therefore fails at every
`2≤n≤card I/2`. More generally, every positive eventual threshold satisfies

```text
n₀ ≥ card I / 2^(ε+1).
```

Along the assembler's present proof chain, `ε=g/404`. With the identity-lift character format,
`card X=card I=φ(N)+1`. Hence, for fixed or bounded `g`, there is no `N`-independent threshold for
the compression statement or for the conjunction of premises used by the current proof chain.

This does **not** say that a threshold above `5` excludes every degree in the unbounded range `n≥5`.
It excludes only degrees below the threshold; all sufficiently large degrees remain available. Nor
does it exclude an explicitly chosen diagonal `n(N)`.

## 2. Lemma MA11-B — uniformity of the assembler's actual conclusion is open

> **Superseded by MA11.2.** The question asked here is answered in the negative: the assembler's
> existential conclusion has no threshold that is uniform in `N`, and the obstruction is a property
> of the conclusion, not of the library's proof of it (grid obstruction, `ma11b_grid_threshold.lean`).
> The four escapes listed below — a different proof, a growing `g(N)`, a lift onto a bounded `X`, a
> specialized assembler — are each closed in MA11.2 §6. The text below is kept as written.

**Status: open / pending.**

The remaining question is whether the existential probe conclusion of `Multiplicity.assemblyStep`,
or a specialized variant, admits uniform or adequately controlled thresholds as the character format
varies with `N`.

Compression failure at small `n` does not imply failure of the assembler's existential conclusion:
the current proof has only the one-way implication

```text
compression-good n + other eventual premises ⇒ assembler-good n.
```

A different proof could avoid compression. MA11-A also does not exclude a growing `g(N)`, a lift
onto a bounded `X`, or a specialized assembler. Consequently the general uniformity obligation is
not false on the present evidence.

The correct path-tree classification is therefore:

```text
Uniform thresholds / character format as N varies       pending
├── current compression-step uniform threshold          dead / disproved
└── general assembler or specialized-variant uniformity pending / open
```

## 3. Correction of the budget limb

The proximity computations survive with their hypotheses:

```text
Branch A (P>0, τ=|T^×|>0):  P ≤ 2H-log τ,
Branch B (e(u)=1):          P ≤ H.
```

Here `Δ≤1/2` comes from the current assembler's order bound, not from abstract
`norm_splitDot_step` alone. At `P=0`, the conditional `hvan` hypothesis supplies no vanishing, but
the local budget can be estimated directly.

Define

```text
R = exp(n(D+F+4+H-ΔP)),
B = exp(n(log(Φ+1)+4)),
C = n(n-1)·Φ·ε·N,
τ = |T^×|.
```

The bridge and norm estimate give `n(n-1)Φτ≤R`. The correct additional inequalities are **lower**
bounds on `R`:

```text
Branch A (0≤Δ≤1/2):  R ≥ B·τ^(nΔ),
Branch B:            R ≥ B,
P=0:                 R ≥ B.
```

MA11's displayed step to

```text
n(n-1)Φτ ≤ B·max(1,τ^(nΔ))
```

is invalid: it replaces the upper-bound quantity `R` by a smaller quantity. It is withdrawn, along
with the subsequent case analysis presented as a proof of a universal no-target conclusion.

The valid arithmetic declaration `budget_absurd` proves `B>C` for `n≥4`, `0<ε≤1`, and its stated
totient hypotheses. It therefore gives the following narrower results:

* **Branch B or `P=0`:** `R≥B>C`, so the norm estimate cannot deliver the target.
* **Branch A with `τ≥1`:** `R≥B·τ^(nΔ)≥B>C`, so it again cannot deliver the target.
* **Branch A with `0<τ<1` and `nΔ>0`:** no fixed-`N` contradiction follows. For each fixed `ε`,
  however, the target `τ≤εN` is trivial once `N≥1/ε`; `τ=0` is immediate.

Thus the surviving budget statement is only a conditional obstruction for the existing Archimedean
estimate in the nondegenerate regime. It does not prove "no admissible copy number at any `N`" and
does not close Lemma MA11-B or alternative Archimedean arguments.

## 4. Verification and scope

`ma11_uniform_threshold.lean` compiles under the pinned Lean 4.36.0 / Mathlib snapshot with no
`sorry`. `compress_requires_choose_le`, `not_compressHolds_of_small`, and `budget_absurd` are
mathematically valid. The first two establish Lemma MA11-A; the third is only the arithmetic comparison
`B>C`, not the withdrawn budget reduction.

No Type-II estimate, probe-existence result, or general assembler impossibility theorem is claimed.
No production module, trusted import list, or platform catalogue was changed.

---

# MA11.2 — grid obstruction for the assembler's conclusion (split in MA11.2.1)

> **Scope correction.** The conditional grid theorem is valid, but the advertised application-level
> disproof is not established. Scalar `tensorSupply` bounds do not imply the library's
> layout-dependent `TP` predicate. MA11.2.1 therefore separates the grid theorem, exact source
> instantiation, cheap-locus containment, character-house composition, and specialized variants. The
> actual character-application and general/specialized uniformity claims remain open.

**Milestone type:** a kernel-checked obstruction to the existential probe conclusion of the
assembler (`ma11b_grid_threshold.lean`, namespace `B1B1Port.MA11B`, 0 `sorry`, twelve theorems with
axioms `[propext, Classical.choice, Quot.sound]`), together with the paper-level identification of
the cheap locus in the library's price model. No Type-II estimate is claimed.

This milestone answers MA11.1 §2. **Lemma MA11-B is false.** The existential probe conclusion of
`Multiplicity.assemblyStep` admits no threshold that is uniform in `N`, and the obstruction does not
use the library's proof: it is forced by the conclusion itself. The threshold is at least the
`log₂` of the house bound of the cheap locus, and at least the side of every grid contained in the
cheap locus; for the character format both quantities grow with `N`.

## 1. The conclusion, restated

`Dual/Multiplicity.lean:533` and the class field `Multiplicity.lift` (`Dual/Spec.lean:56-71`) produce,
for all sufficiently large `n`, an integral probe `f : (Fin n → I) → ℤ` with

```text
|f i| ≤ 2^(C·n)                      (C = 10^6·B·h/g)
splitDot f 0 Y Y ≠ 0                 (Y : I → ℤ the prescribed target)
PairVanishes f θ a b                 for every cheap base a and every cheap direction b
```

where the cheap base locus `A` is the set of algebraic-integer atoms of house `≤ e^H` and price
`≤ w−g`, and the cheap direction locus `B` is the set of atoms of price `≤ w+d`. This is
`AssemblerHolds` in the Lean file, with `PairVanishes` restated from `Dual/SplitPower.lean:124`.

The order-zero instance of `PairVanishes` is `splitDot f 0 a b = 0`, and

```text
splitDot f 0 a b = Σ_i f(i)·∏_k a(i_k) =: F(a)
```

(`splitDot_zero_eq_form`, kernel-checked). So the conclusion says exactly: **the degree-`n` form `F`
of the probe vanishes on the whole cheap base locus and does not vanish at `Y`.** Nothing else in
the conclusion is used below — in particular not the coefficient height, not the symmetry of the
probe, not the price gap, not the lift.

## 2. The grid lemma

`F` is a polynomial of degree at most `n` in each coordinate. A polynomial of degree at most `n` in
each variable that vanishes on a grid with at least `n+1` points in each variable vanishes
identically.

**Lemma MA11-C [K-port]** (`form_eq_zero_of_grid`). Let `S_i` be finite sets with `|S_i| ≥ n+1`. If
`F(x) = 0` for every `x` with `x(i) ∈ S_i` for all `i`, then `F ≡ 0`. ∎

The proof is the usual induction over the coordinates that are still free: with all but one
coordinate fixed, `t ↦ F(x[j ↦ t])` is a polynomial of degree `≤ n` with `n+1` roots, hence zero.

## 3. The threshold obstruction

**Theorem MA11-D [K-port]** (`not_assemblerHolds_of_grid`). If the cheap base locus contains a grid
with at least `n+1` points in each coordinate, and the cheap direction locus is nonempty, then the
assembler's conclusion cannot hold at copy number `n`.

*Proof.* For every grid point `a` and any cheap direction `b`, the order-zero part of
`PairVanishes f θ a b` gives `F(a) = 0`; Lemma MA11-C gives `F ≡ 0`, contradicting
`splitDot f 0 Y Y ≠ 0`. ∎

Two concrete grids, both kernel-checked:

| grid in the cheap base locus | consequence |
|---|---|
| the integer box `{0,…,W}^I` | `n > W` (`not_assemblerHolds_of_box`) |
| the geometric grid `{1,2,4,…,2^W}^I` | `n > W` (`not_assemblerHolds_of_geom_grid`) |

## 4. The two grids in the library's price model

The library's price is the `TP` functional, an asymptotic tensor-supply condition: the price of an
atom is the logarithm of the number of distinct degree-`n` tensor powers `∏_k a(i_k)`, per copy
(the "many symmetric copies cost only `ε·n` extra bits" of `Dual/Symmetric.lean`). Both grids are
algebraic-integer atoms with integer coordinates, which every conjugate fixes, so only the house
and price conditions matter, and the supply bounds below hold for every conjugate.

* **Geometric grid.** House `2^W`, so it is inside the house bound exactly when `W ≤ H/log 2`. Its
  degree-`n` tensor supply is at most `W·n + 1` (`tensorSupply_geom_grid_le`, kernel-checked: the
  products are the `2^s` with `0 ≤ s ≤ W·n`), so its per-copy supply rate is `(W·n+1)^(1/n) → 1`.
  It is therefore cheap at **every** positive price level, however large the price gap `g` is: at
  copy number `n` the price condition is `(width)·log(W·n+1)/n ≤ w−g`, which for `W = ⌊H/log 2⌋`
  holds for every `n ≤ W` as soon as `(w−g)·W ≥ width·log(W²+1)` — automatic for any fixed positive
  price level and large `H`. The application cannot evade this by taking `w−g` small: `w−g` is at
  least the price of the perturbed atom `a−e` that the mechanism separates, which is positive.
* **Integer box.** Its degree-`n` tensor supply is at most `W^n + 1` (`tensorSupply_box_le`,
  kernel-checked), so its per-copy rate is at most `W+1`, independently of `n`. In this model it is
  cheap at level `w−g` exactly when `(width)·log(W+1) ≤ w−g`, i.e. `W ≲ 2^((w−g)/width)`.

**Theorem MA11-E [K-port]** (`assembler_requires_copy_gt_logb_house`). If the cheap base locus
contains every atom whose coordinates are powers of `2` not exceeding `e^H`, then the copy number
exceeds `log₂ e^H = H / log 2`. ∎

So the threshold of the conclusion is at least

```text
max( log₂ e^H ,  side of the largest integer box in the cheap locus )
```

and the first term is completely independent of the price parameters. The second term is the
alphabet size of the cheap locus; with the natural price level it reproduces the scale of MA11-A
for the *conclusion*: the application must take `w` at least the price of the Goldbach atom, so if
that atom has a generic supply (all `φ(N)+1` coordinate values multiplicatively independent), then
`w ≳ width·log(φ(N)+1)` and `n ≳ min(e^H, φ(N)·2^(−g/width))`.

**Theorem MA11-F [K-port]** (`no_uniform_threshold`). For a family of formats whose cheap base loci
contain boxes `{0,…,W_N}^(I_N)` with `W_N → ∞`, the threshold of the assembler's conclusion is
unbounded along the family. ∎

## 5. The character format

For `I = Chars(N) ⊕ {1}` with `a(χ) = D_χ`, `b(χ) = conj P_χ`, `a(1) = 1`, `b(1) = 0` (MA8 §1,
MA10), the direction leg is an atom of the same house bound `e^H`, so `e^H ≥ max_χ |P_χ|`.

**Lemma MA11-G [K-port]** (`norm_Pchi_one_ge`). For even `N ≥ 4`, `|P_{χ₀}| ≥ log(N/2)`. ∎

*Proof.* Bertrand's postulate gives a prime `p` with `N/2 < p < N`; such `p` is coprime to `N`, so
it contributes `Λ(p) = log p` to `P_{χ₀} = Σ_{N/2<s<N} Λ(s)·χ₀(s)`, and all other terms are
nonnegative. ∎

**Theorem MA11-H [K-port]** (`character_format_copy_gt_logb_log`). At the character format, every
copy number at which the assembler's conclusion holds exceeds `log₂ log(N/2)`. ∎

In particular the threshold is not uniform in `N`. The kernel-checked bound is the weak one; the
paper-level bounds are sharper:

* `|P_{χ₀}| = Σ_{N/2<s<N, (s,N)=1} Λ(s) ≍ N/2` (Chebyshev), so `e^H ≳ N` and the threshold is
  `≳ log N / log 2`;
* if the two legs are given separate house bounds, the base leg still forces growth:
  `max_χ |D_χ| ≥ |c_k| = log r + log q ≳ 2·log U` for any semiprime `k = rq` with `r,q > U`
  primes, `2rq < N` and `(rq,N) = 1` (character orthogonality), and `max_χ |D_χ|² ≥ Σ_{k<N/2,(k,N)=1} |c_k|² ≫ N log N`
  (Parseval), so the base-leg house bound is `≳ N^(1/2)` and the threshold is `≳ log N` there too.

## 6. Why the escapes of MA11.1 §2 do not apply

| escape named in MA11.1 §2 | status after MA11.2 |
|---|---|
| a different proof that avoids compression | closed — the obstruction is a property of the conclusion, not of the proof |
| a growing price gap `g(N)` | closed — the geometric grid is cheap at every positive price level, so the `log₂ e^H` bound is independent of `g` |
| a lift onto a bounded `X` | closed — the probe and the cheap locus live on the raw format `I`; the grid is in `A ⊆ (I → qbar)` |
| a specialized assembler | **not closed in general.** A variant retaining vanishing on the same growing grid inherits the obstruction; reduced-locus and finite-prescribed-pair variants are outside it. In particular, `PairVanishes.far` needs only one appropriate pair, so finite-pair variants cannot be dismissed as giving no separation. See MA11.2.1 |

The path-tree classification of MA11.1 §2 becomes:

```text
Uniform thresholds / character format as N varies       dead / disproved (MA11.2)
├── current compression-step uniform threshold          dead / disproved (MA11.1 Lemma MA11-A)
└── general assembler or specialized-variant uniformity dead / disproved (MA11.2)
```

## 7. What is and is not kernel-checked

* **Kernel-checked** (`ma11b_grid_threshold.lean`, 0 `sorry`, three standard axioms): the grid lemma
  and its `splitDot` form; the grid obstruction for a general grid, for the integer box and for the
  geometric grid; the two tensor-supply bounds; the house obstruction `n > log₂ e^H`; the
  no-uniform-threshold statement for a family; the Bertrand lower bound for `|P_{χ₀}|`; and the
  character-format statement `n > log₂ log(N/2)`.
* **Paper-level.** The identification of the cheap locus with the atoms of house `≤ e^H` and price
  `≤ w−g`, and the supply-based reading of the price functional (the library is not in the port, so
  the containment of the geometric grid in the cheap locus is a hypothesis of the theorems, not a
  checked fact); the Chebyshev and Parseval sharpenings of §5; the price-level analysis for the
  integer box; the fact that the two legs share the house parameter `H`, as they do in
  `norm_splitDot_step` and `PairVanishes.far`.

## 8. Scope and caveats

* This is a statement about the assembler's conclusion. It says nothing about `T_II(N)` or about
  any other route; the budget limb of MA11.1 §3 is unchanged, and the specialized-assembly node
  stays open both as a *bridge-compatibility* question and as a possible uniformity variant under
  the narrower hypotheses recorded in MA11.2.1.
* The obstruction is not an artifact of the current proof: no probe of degree `n` — with any
  support, any coefficient height, any symmetry — can vanish on a grid of side `n+1` in each
  coordinate and be nonzero at the target.
* The MA10 prescribed probe `signProbe` is not an assembler output in this sense: it does not
  vanish on the cheap grid (at `n = 2` its form is `Σ_χ χ(−1)·x(χ)²`, which is nonzero on the
  indicator of a single character). This is consistent with MA2 §5 and with Theorem MA11-D.
* No production module, trusted import list, or platform catalogue was changed.

---

# MA11.2.1 — the revised MA11-B split: from the grid theorem to an actual application

**Milestone type:** scope correction following an independent source/mathematics audit. No new Lean
declarations and no Type-II estimate are claimed. This section supersedes MA11.2's application-level
headline, its claim to close all four escapes, and its combined general/specialized-variant verdict.
It does not alter any declaration in `ma11b_grid_threshold.lean`.

The audit makes a distinction that the initial split did not state sharply enough: the port's
`tensorSupply` counts **scalar entry values**, whereas the library's `TP` is a synthetic,
layout-dependent exact wire-supply predicate. The former cannot be substituted for the latter.

## 1. Lemma MA11-B1 — the algebraic grid obstruction

**Status: closed / kernel-verified.**

For the degree-`n` probe form

```text
F(x) = Σ_i f(i)·∏_k x(i_k),
```

order-zero `PairVanishes` gives `F(a)=0` for every cheap base atom `a`. If the cheap base locus
contains a grid with at least `n+1` points in every coordinate and the direction locus is nonempty,
then `form_eq_zero_of_grid` forces `F≡0`, contradicting `splitDot f 0 Y Y≠0`.

Thus no probe satisfying that conclusion exists at copy number `n≤W` when the cheap locus contains
an integer or geometric grid of side `W+1`. This statement is independent of the assembler's proof,
the probe's support, its coefficient height, and its symmetry.

The Lean file compiles under the pinned Lean 4.36.0 / Mathlib snapshot with zero `sorry`; all twelve
printed declarations use only `[propext, Classical.choice, Quot.sound]`.

## 2. Lemma MA11-B2 — exact instantiation of the source assembler

**Status: mostly routine, but not yet formalized.**

The formal `AssemblerHolds` statement uses sets of complex functions. The source assembler instead
quantifies over `qbar`-valued `Atom`s with:

```text
integrality in every coordinate,
‖σ(T i)‖ ≤ 2^B for every conjugate σ,
TP of every conjugate, after the prescribed lift, at the chosen price.
```

An exact application must therefore identify canonical complex images, include all-conjugate and
lifted `TP` conditions, and convert the source house `2^B` to any chosen natural-log house by
`H=B·log 2`. The downstream `H` in `norm_splitDot_step` is not automatically the assembler's `B`.

Direction nonemptiness itself is routine: the zero algebraic atom is integral, satisfies every house
bound, and is cheap at every price by `TP.zero`, including after an entry or Laurent lift.

This node is largely bookkeeping, but it must not identify an upper bound on the houses of members
of `A` with the reverse containment needed by the grid theorem.

## 3. Lemma MA11-B3 — actual cheap-locus containment

> **Status update (MA11.2.8):** B3 is split into B3a–B3d below. The finite-`n` wire construction B3b
> is only a positive-or-negative experiment; no `ShortSupply` witness or counterexample has been
> constructed, and all four nodes remain unstarted and off-path.

> **Status update (MA11.2.9):** B3a is closed. The exact instance is specified and both smoke tests
> are kernel-checked against the real `TP`/`ShortSupply`; the containment proposed here is refuted
> whenever `w−g < 0`, a regime the source's hypotheses do not exclude. B3b–B3d remain unstarted and
> must be stated for the amended instance. See the final milestone below.

> **Status update (MA11.2.12–13):** B3b1 is closed negatively for the copied `posInstance`. On that
> wire layout the grid atom `2^{i.1 ∧ i.2}` is not cheap at price `w−g = 1/2`, so
> `¬ posInstance.containment` is kernel-checked. The general wire-price barrier is paper-level. Other
> nonconstant/growing instances remain open under B3b2. B3c and B3d have no input for this instance,
> but are not independently refuted. See the final milestone below.

**Status: open / currently missing.**

The library defines

```text
TP L T p :=
  ∀ ε>0, eventually in n,
    ShortSupply (L.pow n) (tpow T n) ((p+ε)n) (εn).
```

This requires exact wire-network representations with both cost and short-sum budgets. It depends on
the layout and, in `Multiplicity.lift`, on the lifted tensor. By contrast, `tensorSupply` in
`ma11b_grid_threshold.lean` is only the set of scalar values

```text
{ ∏_k a(i_k) | i : Fin n → I }.
```

Small scalar value supply does not by itself supply the required summands or indicator tensors.
Consequently the following assertions are unproved:

* geometric grids are cheap at every positive price;
* their price is `width·log(Wn+1)/n`;
* integer boxes are cheap "exactly when" the displayed inequality holds;
* the character cheap locus contains a house-sized geometric grid.

The integer-box assertion is additionally an upper bound, not an exact characterization. A valid
proof must construct `ShortSupply` witnesses for every grid atom, every conjugate, every required
lift/evaluation, and the chosen price sequence.

The sign of `w−g` also needs explicit treatment. The source does not assume `0<w−g`; an upper-bound
predicate at an atom does not define a positive scalar price. A zero tensor is cheap at negative
prices, and a nonzero tensor can be cheap at zero. Growing `g(N)` can therefore make the proposed
grid hypothesis fail unless a separate argument rules this out.

## 4. Lemma MA11-B4 — character house growth and composition

> **Status update (MA11.2.12–13):** the growth inputs and the conditional composition below are
> unchanged and stay verified, but the grid-containment premise is refuted on the copied
> `posInstance` branch (MA11-B3b1). No nondegenerate growing character-grid instance is currently
> known to satisfy that premise; other instances remain open under B3b2.

**Status: growth inputs valid; composition conditional on MA11-B2 and MA11-B3.**

The Bertrand lower bound is correct: for even `N≥4`,

```text
|P_{χ₀}| ≥ log(N/2).
```

If the literal direction atom is admitted with shared house `e^H`, then `e^H≥|P_{χ₀}|`. Combining
this with house-sized grid containment would give

```text
n > log₂ log(N/2).
```

There is also a stronger potential source of growth for the genuine `Multiplicity.lift`: its premise
`card I≤2^B` forces

```text
B_N ≥ log₂(φ(N)+1)
```

on the character format. If geometric-grid containment at house `2^(B_N)` were proved, the grid
obstruction would give `n>B_N`, without relying on the direction's principal entry. The same missing
`TP` containment remains indispensable.

The Chebyshev and Parseval sharpenings do not repair that gap. The Parseval assertion must also state
its cutoff and large-`N` regime; it is not true for arbitrary `U`, since large `U` can make every
`Dχ` vanish.

The precise surviving conclusion is therefore:

> If specified actual cheap base loci contain grids of sizes growing without bound, and direction
> loci are nonempty, then any copy numbers at which the exact assembler conclusion holds must grow
> without bound.

This is a conditional family statement, not yet a disproof for the actual character assembler.

## 5. Lemma MA11-B5 — specialized, reduced-locus, or copy-dependent variants

> **Status update (MA11.2.3):** the normalized integral single-pair fragment is now proved exactly
> in `ma11b5_reduced_locus.lean`, together with a general `θ≥1` no-go. The bridge-compatible
> Goldbach application and a useful uniform budget remain open. MA11.2.6 splits these into B5a
> (verified) and B5b (pending); see the final milestones below.

**Status: open / pending.**

MA11-B1 does not exclude a specialized theorem that:

* requires vanishing only on selected Goldbach atoms or on a reduced, grid-free cheap locus;
* changes the house or price structure, including separate base and direction bounds without the
  additional growth argument; or
* allows house and price parameters to depend on the copy number.

A variant retaining order-zero vanishing on the same growing grids does inherit the obstruction.
Variants without that hypothesis remain outside it. In particular, `PairVanishes.far` needs only one
appropriate pair, so a finite prescribed-pair theorem can feed it; MA11.2's initial universal claim
that such variants give no separation is withdrawn.

## 6. Resulting classification

```text
Uniform thresholds / character format as N varies       pending
├── current compression-step uniform threshold          dead / disproved (MA11-A)
├── algebraic grid theorem                              closed / verified (MA11-B1)
├── exact source instantiation                          pending / routine (MA11-B2)
├── actual cheap-locus containment                      split: B3a verified; B3b1 refuted on posInstance, B3b2 open; B3c–d instance-scoped (MA11.2.13)
├── character growth and composition                    conditional (MA11-B4)
└── specialized / reduced-locus / copy-dependent forms  split: B5a verified, B5b pending (MA11.2.6)
```

No different proof, growing `g(N)`, bounded lifted `X`, or specialized variant is closed without the
corresponding grid-containment and house hypotheses. Nothing here proves or disproves
`T_II(N)=o(N)`, produces a compatible Goldbach probe, or closes `TP`-cheapness, integrality, target
representation, or the principal-character obligation. The MA11.1 budget correction is unchanged. No
production module, trusted import list, or platform catalogue was changed.

---

# MA11.2.2 — B2/B4 formalization (`ma11b2_b4.lean`) and the four-status viewer convention

**Milestone type:** Lean formalization of the MA11.2.1 B2 transfer core and B4 conditional
composition (`research` file `ma11b2_b4.lean`, namespace `B1B1Port.MA11B`, compiled under the pinned
Lean 4.36.0 / Mathlib snapshot, EXIT=0, zero errors, no `sorry`), plus a path-tree status convention
change. No Type-II estimate is claimed, and no unconditional character-assembler disproof is claimed.

## 1. What is now kernel-checked

**MA11-B2 forward-transfer core.** Canonical complex image `qbar → ℂ` and its injectivity;
coordinate integrality; all-conjugate house over every embedding; the conversion
`2^B = exp(B·log 2)` and weakening to any `H ≥ B·log 2`; ring-hom commutation with
`splitPower`/`splitDot`; the forward transfer `SourceAssemblerHolds ⟹ AssemblerHolds` on the
complex-image cheap loci; zero-atom integrality and every house bound. The transfer is forward
only: a house upper bound on locus members is not the reverse grid containment.

**MA11-B4 growth and conditional composition.** `card I ≤ 2^B ⟹ B ≥ log₂(card I)`; character
format cardinality `φ(N)+1`; the powers-of-two grid route `B < n` and `log₂(φ(N)+1) < n`; the
principal-direction bound `log(N/2) ≤ e^H`; the composed `n > log₂ log(N/2)`; and the family
statements "growing grids/boxes + `AssemblerHolds` at `n(N)` ⟹ `n(N) → ∞`". Every application
keeps the MA11-B3 grid-containment as an explicit hypothesis.

## 2. What remains open

* **MA11-B2 exact library instantiation**: identify the library's actual `Multiplicity.lift`
  conclusion and layout-dependent lifted `TP` with the abstract `SourceAssemblerHolds` model;
  discharge zero-atom cheapness via the library `TP.zero` (every price, after entry/Laurent lift);
  handle lift/price and the sign of `w−g`. Bookkeeping, but against the real source.
* **MA11-B3**: the cheap-locus containment itself — `ShortSupply` witnesses for grid atoms, all
  conjugates, all lifts, at the claimed prices. New mathematics, unchanged.
* **MA11-B5**: specialized/reduced-locus/copy-dependent variants. Untried.

## 3. Four-status viewer convention

`ATG.html`/`ATG.json` now use four statuses:

* **verified** — kernel-checked Lean result or source-checked library component (unchanged).
* **dead** — closed analytically, refuted, or shown insufficient (unchanged).
* **pending** — *work in progress or partially established*; not yet proved or disproved
  (narrowed: previously also covered untried nodes).
* **unstarted** — open, with no substantive work yet (new).

Reclassified to `unstarted`: both all-conjugates TP-cheapness nodes, the uniform `r,N` diagonal,
the four post-MA7 open alternatives (non-pair-supported probe, different polarization, additional
coordinates, different vanishing source), the specialized assembly theorem, the independent lower
bound vs the `n=2` threshold, the logarithmic algebraic independence shortcut, the
principal-character main term, MA11-B3, and MA11-B5.

Newly `verified` (Lean in this repository): MA8 §3 conditional `n=2` perturbation/budget bound
(`ma8_n2_budget.lean`), MA2 §3 exact prime-power decomposition (`ma2_prime_power.lean`), and
MA11-B4 growth/conditional composition (`ma11b2_b4.lean`). MA11-B2 stays `pending` with its
verified transfer core recorded. MA11-B1 remains verified; MA11-A and the withdrawn MA11/MA11.2
headlines remain dead.

No production module, trusted import list, or platform catalogue was changed.

---

# MA11.2.3 — MA11-B5: an exact normalized single-pair criterion, with Goldbach compatibility still open

**Milestone type:** explicit reduced-locus construction and two no-go boundaries, kernel-checked in
`ma11b5_reduced_locus.lean` (namespace `B1B1Port.MA11B5`, no `sorry`). This partially resolves
MA11-B5: a normalized integral single-pair variant is proved exactly, while a bridge-compatible
Goldbach assembler with a useful uniform budget remains open. No Type-II estimate is claimed.

## 1. An explicit probe on a reduced locus

Let `u` be a normalized unit coordinate, and assume

```text
Y(u) = 1,   a(u) = 1,   b(u) = 0.
```

Fix another coordinate `k`, and suppose `q ∈ ℤ[X]` satisfies

```text
q(a(k)) = 0,   q(Y(k)) ≠ 0.
```

For a positive integer `R`, put `p=q^R` and `n=deg p`. For each `m≤n`, use the single prefix word
with `k` in its first `m` positions and `u` in the remaining positions. Putting the coefficient
`p_m` on that word defines an integral probe `polynomialProbe u k p`. Homogeneity is essential:
the unit coordinate is what represents the lower-degree terms of `p`.

The exact identity, formalized as `splitDot_polynomialProbe_eq_coeff`, is

```latex
\operatorname{splitDot}(f,j,a,b)
  = [t^j]\,p(a(k)+t\,b(k)).
```

At the target, `polynomialProbe_target` gives `splitDot f 0 Y 0 = p(Y(k))`, which is nonzero.
Since `q(a(k))=0`, the polynomial `q(a(k)+t b(k))` has zero constant term. Hence its `R`-th power
is divisible by `t^R`, and `polynomialProbe_pow_coeff_eq_zero` proves

```text
splitDot f j a b = 0     for every j < R.
```

The construction works for every normalized direction `b`, not just one direction. In particular,
a base separator also supplies the whole direction family `(b+t·e)` occurring in
`norm_splitDot_step`, provided that family has the same normalized unit coordinate.

## 2. Copy-dependent rate and minimal-polynomial separation

`polynomialProbe_pow_pairVanishes` upgrades the coefficient vanishing to `PairVanishes f θ a b`
whenever

```text
θ · deg(q^R) < R.
```

Over `ℤ`, `deg(q^R)=R·deg q`. Thus, for every `R>0`, a single fixed rate satisfying

```text
θ · deg q < 1
```

works at copy number `n=R·deg q`; this is
`polynomialProbe_pow_pairVanishes_of_degree`. The algebraic degree and the copy number are explicit,
rather than hidden in an eventual threshold.

For an algebraic integer `α` and an integer `y` with `α≠y`, the minimal polynomial `minpoly ℤ α`
annihilates `α` but cannot vanish at `y`. Otherwise the corresponding minimal polynomial over `ℚ`
would have the rational root `y`, forcing `α=y`. This is formalized as
`minpoly_int_aeval_ne_zero`. Consequently `exists_integral_singlePair_probe` constructs the probe
directly over the source assembler's `qbar`, using only integrality and separation in one coordinate.
The canonical map `qbar → ℂ` is used only for transfer and is injective.

The main theorem `exists_probe_below_order_iff_ne_target` packages the exact criterion. For every
prescribed order `R>0`, normalized integral atoms satisfy

```text
(∃ n f, splitDot f 0 Y 0 ≠ 0 ∧ ∀ j<R, splitDot f j a b = 0)
  ↔ a ≠ Y.
```

The reverse direction chooses a coordinate on which `a` and `Y` differ and applies the minimal
polynomial construction. The forward direction is just order-zero vanishing: if `a=Y`, then
`splitDot f 0 a b` is independent of `b` and equals the target value. Thus the target itself is an
unavoidable exceptional atom, also recorded separately as `not_pairVanishes_at_target`.

This proves that the grid obstruction really can be escaped by a finite, grid-free locus. It does
not assert interpolation for non-normalized or non-algebraic atoms; those hypotheses cannot simply
be discarded.

## 3. A general no-go for rates `θ ≥ 1`

For any probe, define its line polynomial by

```latex
Q_{f,a,b}(t)=\sum_i f(i)\prod_r(a(i_r)+t\,b(i_r)).
```

Its degree-`j` coefficient is `splitDot f j a b` (`lineForm_coeff`). If `b=Y-a` and `θ≥1`, then
`PairVanishes` kills every coefficient through degree `n`; higher coefficients vanish automatically.
Therefore `Q` is identically zero, and evaluation at `t=1` gives

```text
splitDot f 0 Y 0 = 0.
```

This is `splitDot_target_eq_zero_of_pairVanishes_far_of_one_le`. Hence no specialized or
copy-dependent `far` assembler with nonzero target can use an effective rate `θ≥1`. This boundary
is independent of the grid theorem and of all price and house hypotheses.

## 4. What this feeds, and what it does not

For the `PairVanishes.far` direction `b=Y-a`, the normalized conditions at `u` are automatic from
`Y(u)=a(u)=1`. Assuming `a≠Y`, `R>0`, and the rate restriction `θ·deg(q)<1` (or directly
`θ·deg(q^R)<R`), the construction supplies its vanishing and target-nonvanishing inputs. The
remaining `far` hypotheses, including `P≥0`, are not supplied. The alphabet bound, target bound,
`D+F+4+H<θP`, and any quantitative conclusion still have to be supplied.

**Height update (MA11.2.5):** the explicit power probe has a fixed exponential rate for each fixed
`q`, independent of `R`; see the final section below. The rate still depends on the selected atom
through `q=minpoly ℤ (a k)`, so this is not a height bound uniform over a varying reduced locus.

Most importantly, the new `f` is **not** the prescribed `signProbe` from MA10. The construction
controls target evaluation and local vanishing but does not prove the Goldbach readout identity

```text
splitDot f 1 (bridgeA U N) (bridgeB N)
  = n(n−1)·φ(N)·unitTypeIIAt U N.
```

Replacing the readout probe by an arbitrary interpolant would trivialize the bridge obligation and
is not a proof of a Type-II estimate. A useful remaining B5 theorem must combine, for the *same*
probe, the reduced-locus vanishing, a nontrivial Goldbach readout, controlled coefficient height,
and the proximity/uniformity budget. MA9's prescribed-support order cap and the MA6/MA7 padding
constraints are unaffected.

**Resulting status:** the normalized integral single-pair fragment is **verified**; the unrestricted
all-cheap-locus claim is not revived; the bridge-compatible specialized/copy-dependent Goldbach
assembler is **pending**, not proved or disproved. In MA11.2.6 these become respectively B5a and
B5b. MA11-B3 is untouched.

## 5. Verification and scope

`ma11b5_reduced_locus.lean` compiles under Lean 4.36.0 / Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
and `lake build ATG` succeeds. The printed declarations use only
`[propext, Classical.choice, Quot.sound]`. Nothing here proves or disproves `T_II(N)=o(N)`, constructs
`TP`-cheapness witnesses, or closes the principal-character, target-representation, or uniform
`N,r` obligations. No production module, trusted import list, or platform catalogue was changed.

---

# MA11.2.4 — the off-path viewer flag

**Milestone type:** path-tree convention change. No mathematics, no Lean, and no status change.

`ATG.html`/`ATG.json` add an **orthogonal** `offPath` flag, rendered as a second badge beside the
status badge, with its own filter, stat, and legend entry. It marks nodes that are **not on the
logical path to the Type-II conclusion**: audits, no-gos, constraints, fixed-`N` numerics, and
withdrawn claims. They prune strategies or sanity-check candidates, but cannot themselves be steps
of the positive proof. Status (`verified`/`pending`/`unstarted`/`dead`) is tracked independently:
MA11-B1 is verified *and* off-path; MA11-B3 is unstarted *and* off-path; MA11.1 §3 is pending *and*
off-path.

Flagged (51 nodes after the B3 split in MA11.2.8): the MA3 obstruction audit subtree (including the logarithmic-independence
shortcut), the MA9 prescribed-support subtree, MA11-A, the MA11-B1–B4 audit pieces, the MA11.1 §3
budget limb and scope nodes, the withdrawn MA11/MA8 §2 claims, MA8 §3–§4 (conditional constraint
and numerics), the dead representation/summation/finite-place/naive-`n=2`/Branch-1 leaves, the
prescribed-support shortcut correction, the closed Mirror subtree, and the M258–M281 dead-model
subtree.

**Explicit exceptions (on-path).** MA11-B5 and its parent container are *not* off-path: MA11.2.3's
normalized reduced-locus polynomial probe is a positive construction candidate (exact single-pair
criterion, kernel-checked), with Goldbach readout compatibility, height rates uniform over varying
atoms, TP-cheapness, proximity budget, and uniform control still open. The secondary routes
(Pressure/Sector, Fan, FrobRead, Primes/Digit) remain on-path as alternative positive routes, and
the uniformity obligation itself is on-path — only its MA11-B audit is off-path. The required hard core
(Goldbach-atom TP-cheapness, probe compatibility, multiplicity-supplied gain, quantitative passage)
is on-path throughout.

No production module, trusted import list, or platform catalogue was changed.

---

# MA11.2.5 — a fixed exponential height rate for the B5 power probe

**Milestone type:** strengthening of MA11.2.3, formalized in the same
`ma11b5_reduced_locus.lean`. No Type-II estimate or atom-uniform height bound is claimed.

For `p : ℤ[X]`, define `absPoly p` by replacing every coefficient with its real absolute value, and
set

```text
coeffMass p = (absPoly p)(1) = Σ_m |p_m|.
```

The coefficient-mass proof shows that this quantity is submultiplicative (`coeffMass_mul_le`), hence

```text
coeffMass (q^R) ≤ (coeffMass q)^R.
```

Possible collisions between prefix words are handled by the triangle inequality, so no injectivity
or `u≠k` assumption is needed for the coefficient estimate. The resulting bound is
`polynomialProbe_pow_le`:

```text
|polynomialProbe u k (q^R) i| ≤ (coeffMass q)^R.
```

If `q` is nonzero and nonconstant, its leading coefficient gives `1≤coeffMass q`. Put

```latex
M(q)=\operatorname{coeffMass}(q),\qquad
F(q)=\frac{\log M(q)}{\deg q},\qquad n=R\,\deg q.
```

Then `polynomialProbe_pow_exp_height` proves

```text
|polynomialProbe u k (q^R) i| ≤ exp(F(q)·n).
```

Thus the rate is **independent of `R`**, exactly the shape required by `norm_splitDot_step` and
`PairVanishes.far`. In the single-pair construction, `q≠0` follows from `q(Y(k))≠0`, and
`0<deg q` follows because a degree-zero polynomial cannot vanish at `a(k)` while remaining nonzero
at `Y(k)` (`natDegree_pos_of_separating`). The package
`exists_singlePair_probe_with_height` combines target nonvanishing, all coefficients below `R`
vanishing, and this fixed exponential height bound.

The dependence is now explicit: `F(q)` is independent of the power and copy number, but it depends
on `q`. For the minimal-polynomial construction, `q=minpoly ℤ (a k)`, so the rate can still vary
with the selected atom. No bound uniform over the Goldbach atoms, over `N`, or over a growing
reduced locus follows. Goldbach readout compatibility, `TP`-cheapness, and the proximity budget
remain exactly as open as in MA11.2.3.

The strengthened file compiles under the pinned Lean 4.36.0 / Mathlib snapshot with no `sorry`;
all printed declarations, including the height results, use only
`[propext, Classical.choice, Quot.sound]`. No production module, trusted import list, or platform
catalogue was changed.

---

# MA11.2.6 — split MA11-B5 into the proved local probe and the open Goldbach application

**Milestone type:** path-tree reorganization. No new Lean declaration and no change to the
mathematical conclusions of MA11.2.3 or MA11.2.5.

The former single B5 node mixed a completed local theorem with an unresolved application. It is now
split as follows:

```text
MA11-B5  specialized / reduced-locus / copy-dependent variants   pending, on-path
├── MA11-B5a  normalized single-pair / reduced-locus probe       verified, on-path
└── MA11-B5b  Goldbach-compatible specialized assembler          pending, on-path
```

**B5a** contains exactly the kernel-checked positive fragment: the criterion `a≠Y` for normalized
integral single-pair separation; the explicit `q^R` probe and its rate condition; the fixed
exponential height `F(q)=log(coeffMass q)/deg q`; and the general `θ≥1` no-go. Calling this node
`verified` does not assert an all-cheap-locus assembler or any Goldbach readout.

**B5b** contains the remaining positive task. One and the same probe must carry B5a's vanishing and
height conclusion as well as the MA10 Goldbach readout, while supplying `TP`-cheapness, target and
proximity data, height control uniform over the selected atoms, and the required uniform `N,r`
control. B5a's arbitrary polynomial probe is not `signProbe`, so B5b is not discharged by
substituting that probe into the bridge. The MA9 support cap and MA6/MA7 padding constraints remain
applicable.

The parent B5 stays `pending`: one child is verified, but the Goldbach-compatible purpose of the
variant remains open. Both nodes are on-path because B5a is a positive construction and B5b is a
possible positive continuation; the auxiliary no-go does not make the parent an audit-only node.
No production module, trusted import list, or platform catalogue was changed.

---

# MA11.2.7 — the node-sized B5b split: product algebra, normalization, fixed-`N` budget, uniformity

> **Status update (MA12):** the explicit product algebra and nondegeneracy/normalization are now
> paper-closed by the changed-legs construction in `ATG-probes-v2.tex`. The repeated-character product
> family has an unconditional paper-level normalized-budget no-go. The literal B5b3 admissibility task
> remains open, and B5b4 has no positive assembly for this failed family. General Q5 and the Type-II
> target remain open. See the final milestone.

**Milestone type:** refinement of the MA11.2.6 path-tree split. No new Lean declaration, no proof
that the product candidate succeeds, and no Type-II estimate are claimed.

B5b was still too broad: it combined the search for a compatible probe with all arithmetic and
analytic obligations. It is now divided into four concrete nodes:

```text
MA11-B5b  Goldbach-compatible specialized assembler             pending, on-path
├── B5b1  product-probe algebra                                 pending, on-path
├── B5b2  product nondegeneracy and normalization               pending, on-path
├── B5b3  selected-atom admissibility and fixed-N budget        pending, on-path
└── B5b4  uniform asymptotic assembly                           pending, on-path
```

## 1. B5b1 — product-probe algebra

Use a candidate `F=G·H`, where `G` is the form of MA10's `signProbe` and `H` is a normalized B5a
polynomial separator on a fresh coordinate. The task is to define the ordered tensor-product probe
representing this product and prove the exact affine-line coefficient identities. In particular,
the degree-one readout must be

```text
F₁ = G₁·H(0) + G(0)·H₁,
```

and order-`R` vanishing of `H` must imply the required reduced-locus vanishing of `F`. This is a
fixed-`N` algebraic task with no `TP`, price, or asymptotic hypothesis. It is the next concrete task,
but it is not yet proved or formalized.

## 2. B5b2 — product nondegeneracy and normalization

Choose the fresh-coordinate legs so that `H₁=0` on the Goldbach line, then prove `H(0)≠0` and
`F(Y)≠0`. Evaluate the resulting readout normalization exactly. Compute the product coefficient
height from the known height of `signProbe` and B5a's rate `F(q)=log(coeffMass q)/deg q`.

Every factor of `H(0)`, every normalization divisor, and every power of the copy number must be
tracked explicitly. The purpose is to prevent an apparent norm-estimate saving from being erased by
the subsequent readout normalization, as happened in the earlier pure-padding calculations. This is
the arithmetic companion to B5b1, not an analytic success claim.

## 3. B5b3 — selected-atom admissibility and fixed-`N` budget

For the explicit product candidate, supply:

* `qbar` integrality and the `IsTarget` representation;
* all-conjugate lifted `TP` for the selected perturbed atoms;
* the proximity vector `e` and its size bound;
* the norm-step parameters and the strict gain `D+F+4+H < (θ'−θ)P`.

Then compute the actual upper bound on the normalized Goldbach readout. This node depends on B5b1
and B5b2 and **references MA11-B3 for the general `TP` obligation rather than duplicating it**. Its
decisive test is whether the separator's coefficient height and readout normalization leave any
genuine gain. The MA9 support cap and MA6/MA7 padding constraints remain mandatory checks.

## 4. B5b4 — uniform asymptotic assembly

Assume a family of fixed-`N` packages from B5b3 with controlled thresholds, heights, prices,
proximity parameters, and readout normalizations. State the required uniformity in `N` and every
auxiliary encoding parameter, justify any diagonal choice, absorb the non-unit reflected error, and
derive the little-`o` conclusion.

This is a precise conditional assembly task. It supplies neither the fixed-`N` packages nor any
interchange of limits without hypotheses. B5b1 and B5b2 can be attacked independently; B5b3 depends
on them and on the relevant admissibility inputs; B5b4 depends on a controlled B5b3 family.

The path tree in `ATG.json` is synchronized with this split. B5a remains verified, while all four
B5b subnodes remain pending and on-path. No production module, trusted import list, or platform
catalogue was changed.

---

# MA11.2.8 — split MA11-B3 into instantiation, finite wire construction, TP propagation, and composition

**Milestone type:** path-tree refinement and precise statement of the missing construction. No new
Lean declaration, no `ShortSupply` witness, and no cheap-locus containment theorem are claimed.
In particular, B3b is **not** presented as known-provable.

B3 previously combined the choice of a source instance, explicit wire networks, an asymptotic limit,
and the character application. It is now split as follows:

```text
MA11-B3   actual cheap-locus containment                         unstarted, off-path
├── B3a   exact instance and smoke tests                         unstarted, off-path
├── B3b   finite-n geometric-grid wire construction              unstarted, off-path
├── B3c   conjugates, lifts, and the TP limit                    unstarted, off-path
└── B3d   growing character grids and B4 composition             unstarted, off-path
```

## 1. B3a — exact instance and smoke tests

> **Status update (MA11.2.9):** this node is closed. The instance is specified in `B3Instance`, both
> smoke tests are kernel-checked against the real definitions, and the sign of `w−g` is settled:
> the containment is false at a negative price. See the final milestone below.

Before attempting a proof, specify the layout `L`, entry or Laurent lift `E`, price `w−g`, house
bound, and geometric-grid width. Treat the sign of `w−g` explicitly; the source does not assume it
is positive. Test zero and singleton-grid instances directly against the real `TP` and `ShortSupply`
definitions.

This small specification node is intended to detect malformed or false instances before substantial
work on wire networks. It supplies no containment evidence by itself.

## 2. B3b — finite-`n` geometric-grid wire construction

> **Status update (MA11.2.12):** this node is closed negatively. The layout-specific counterexample
> exists: for the amended instance, `¬ posInstance.containment` is kernel-checked in
> `ma11b3b_rank_cut.lean`. See the final milestone below.

For one geometric-grid atom at the canonical complex embedding and with the identity lift, seek an
explicit finite-`n` construction containing all of the following:

* a wire network and its exact cost bound;
* the equality certified by `W.layout.Res`;
* the short-sum decomposition and its cardinality bound.

The target is a quantitative bound of the shape

```text
ShortSupply (L.pow n) (tpow a n)
  (p·n + error(n)) (r·n + error'(n)),
```

with errors controlled well enough for the later `TP` limit. A first nonconstant test case is
`a=(1,2)` on a two-letter format.

**No proof of B3b is currently known.** The proved scalar bound `tensorSupply_geom_grid_le` counts
only the values of the products; it supplies neither the wires nor the required summands. B3b may
be resolved positively by explicit witnesses or negatively by a layout-specific counterexample. A
counterexample would refute the proposed containment instance and would also be a valid resolution.

## 3. B3c — conjugates, lifts, and the TP limit

Conditional on B3b, propagate the finite-`n` construction through every required conjugate and every
entry/Laurent lift. Integer grid coordinates should be fixed by conjugation, but that observation
and all lift compatibilities still require exact proofs.

Only after obtaining quantitative finite-`n` bounds should one derive

```text
∀ ε>0, ∀ᶠ n, ShortSupply (L.pow n) (tpow a n) ((p+ε)n) (εn).
```

No inference from scalar supply, or from finitely many values of `n`, to this eventual statement is
claimed.

## 4. B3d — growing character grids and B4 composition

Conditional on B3a–B3c, choose growing house and grid parameters for the character format, verify
the actual cheap-locus containment at the selected prices, and only then compose with the verified
conditional MA11-B4 growth statements. This node supplies neither an unconditional character
assembler disproof nor a uniform-threshold theorem.

The dependency order is B3a → B3b → B3c → B3d, although counterexamples or simplifications found at
any stage should be propagated back to the proposed instance. The path tree in `ATG.json` is
synchronized. B3 and all four children remain `unstarted` and off-path because this is an audit of
the grid-obstruction application, not a positive Type-II construction. No production module,
trusted import list, or platform catalogue was changed.

---

# MA11.2.9 — B3a: exact instance, smoke tests, and the negative-price refutation

**Milestone type:** kernel-checked specification and smoke tests for MA11-B3a (`ma11b3a_smoke.lean`,
namespace `MA11B3a`, 0 `sorry`, all 57 declarations on `[propext, Classical.choice, Quot.sound]`),
written against the **real** library definitions. No `ShortSupply` witness for a nonconstant grid
atom, no cheap-locus containment at a nonnegative price, and no Type-II estimate are claimed.

## 1. What is checked, and against what

B3a asks for the real `TP` and `ShortSupply`, which exist only in `openai/math/lean`. The file
therefore imports the library's own modules

```text
OAI.NumberTheory.Transcendence.Tensor.Dual.Spec         (Atom, EntryLift, Multiplicity)
OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentSpec  (LaurentLift, LaurentMultiplicity)
OAI.NumberTheory.Transcendence.Tensor.Price.Basic       (Supply, ShortSupply, TP calculus)
OAI.NumberTheory.Transcendence.Tensor.Price.Width       (Width, tp_format)
```

and is checked with the library's pinned toolchain, Lean `v4.34.1` — not with the port's `v4.36.0`
snapshot. As in MA1, nothing is imported across the two. The check is

```text
cd ~/github.com/openai/math/lean
lake env lean <this repository>/ma11b3a_smoke.lean     # EXIT=0, no sorry
```

## 2. The exact instance

`B3Instance I X` bundles the hypotheses of `Multiplicity.lift` (`Dual/Spec.lean:56-71`) verbatim —
layout `L : Layout Plane X`, entry lift `E : EntryLift I X`, target `Y : I → ℤ`, the parameters
`w g d h B θ`, `Finite I`, `IsTarget L (E.act Y) w`, `Width L.supp 100`, `100 ≤ B`, both cardinality
bounds, `0 < g ≤ d`, `1 ≤ d ≤ h`, `∀ T, TP L (E.act T) (w+h)`, `0 ≤ θ ≤ 1/2`, and the rate — and
adds the geometric-grid width `W`. The cheap loci are the actual ones,

```text
cheapBase    = { a | Atom (fun T => TP L (E.act T)) B (w-g) a }
cheapDir     = { b | Atom (fun T => TP L (E.act T)) B (w+d) b }
geomGrid I W = { a : I → qbar | ∀ i, ∃ k ≤ W, a i = 2^k }
containment  = geomGrid I W ⊆ cheapBase
```

The algebraic half of the containment is closed here: grid atoms are algebraic integers
(`geomGrid_integral`), satisfy the source house bound `2^B` as soon as `W ≤ B` (`geomGrid_house`),
and every conjugate fixes them (`geomGrid_conj`). Consequently (`containment_iff'`) the containment
is equivalent to one price statement per atom,

```text
∀ a ∈ geomGrid I W,  TP L (E.act (fun i => (a i : ℂ))) (w-g).
```

## 3. The two smoke tests

* **Zero instance.** `atom_zero` and `atom_zero_laurent`: the zero atom is integral, satisfies every
  house bound, and is cheap at **every** price — negative prices included — after any entry or
  Laurent lift. This discharges the direction-nonemptiness remark of MA11.2.1 §2
  (`cheapDir_nonempty`) and puts the zero atom in the base locus at any price
  (`zero_mem_cheapBase`).
* **Singleton-grid instance.** For a general lift the all-ones atom is cheap exactly when the
  lift's sign pattern is cheap (`atom_one_iff`), so the lift has to be priced. For the identity lift
  of `Multiplicity.exists_sep` the answer is exact (`atom_one_iff_idLift`): cheap iff `0 ≤ B` and
  `0 ≤ p`. `atom_one_iff_laurent` is the Laurent version, with the monomial pattern
  `t ^ degree · * sign ·` at every `t ≠ 0`.

At price zero nonzero tensors are cheap (`exists_ne_zero_tp_zero`), matching the remark of
MA11.2.1 §3. None of this supplies a single wire for a nonconstant atom.

## 4. The sign of `w−g`

Wire networks never cost less than zero (`wires_cost_nonneg`), so `Supply L T p` is impossible for
`p < 0` (`not_supply_of_neg`), a short sum at a negative price has no summands
(`eq_zero_of_shortSupply_of_neg`), and therefore

```text
TP L T p  ∧  p < 0   ⟹   T = 0        (eq_zero_of_tp_of_neg, tp_neg_iff)
```

At a negative price the cheap tensors are exactly the zero tensor. The source's hypotheses force
`0 ≤ w` (`isTarget_nonneg`), `0 ≤ w + h` (`w_add_h_nonneg`) and exclude the degenerate lift
`sign = 0` (`sign_ne_zero`), but they do **not** force `0 ≤ w − g`. In that regime the proposed
containment is false:

```text
w - g < 0   ⟹   no atom of geomGrid I W is cheap at price w-g
```

(`not_geomGrid_cheap_of_neg`, and `not_geomGrid_cheap_laurent_of_neg` for the Laurent lift.)
`toyInstance` is a realizable instance of the source's hypotheses with `w − g < 0`
(`toyInstance_neg`), and its containment is false (`toyInstance_not_containment`). The naive
instance of MA11-B3 — the geometric grid inside the cheap base locus, read with the source's
hypotheses as stated — is therefore refuted in that regime. This is the malformed-or-false instance
the node was designed to detect.

## 5. What this changes for B3b–B3d

B3b–B3d are to be stated for the amended instance: `0 ≤ w − g` (equivalently `g ≤ w`), `W ≤ B`, and a
lift whose sign pattern is priced; the identity lift remains the natural candidate. With these side
conditions the B3b target is exactly the displayed price statement of §2, at the canonical
embedding. The conjugate step of B3c for grid atoms is closed here (`geomGrid_conj`: the
all-conjugates condition is a single condition), so B3c keeps only the lift compatibilities and the
`TP` limit, and B3d keeps the growing-parameter choice. `posInstance` (one wire of price `1`,
identity lift, `g = 1/2`) shows that the amended instance is non-vacuous and that the singleton smoke
test passes there (`posInstance_one_mem_cheapBase`); its containment is the statement that every
`{1,2}`-valued function on `Bool × Bool` is cheap at price `1/2` on the wire layout.

The MA11.2 §4 sentence that the geometric grid "is cheap at every positive price level" is not
contradicted; it is now confined to nonnegative prices, where it remains unproved.

> **Status update (MA11.2.12):** that containment statement is false, and it is now kernel-checked:
> `not_B3bTarget` and `posInstance_not_containment` in `ma11b3b_rank_cut.lean`. The amended instance
> stays non-vacuous — the all-ones atom is still cheap at price `1/2` — but the non-local grid atoms
> are not. See the final milestone below.

## 6. Scope and caveats

* B3a supplies no containment evidence at a nonnegative price, no `ShortSupply` witness for a
  nonconstant grid atom, and nothing about `T_II(N)`, the character assembler, or uniformity.
* The refutation concerns the proposed instance, not the grid theorem MA11-B1, which is conditional
  on containment and is unaffected.
* The Lean file is verified with the library's toolchain; no port-toolchain (`v4.36.0`) artifact is
  claimed for it.
* `ATG.json`/`ATG.html` are not yet re-synchronized: they still carry B3a as `unstarted`.

The path tree after this milestone:

```text
MA11-B3   actual cheap-locus containment                    split, off-path
├── B3a   exact instance and smoke tests                    verified (library toolchain), off-path
├── B3b   finite-n geometric-grid wire construction         unstarted, off-path
├── B3c   conjugates, lifts, and the TP limit               unstarted, off-path
└── B3d   growing character grids and B4 composition        unstarted, off-path
```

B3b–B3d remain `unstarted` and off-path. No production module, trusted import list, or platform
catalogue was changed.

---

# MA11.2.10 — split the principal-character obligation

**Milestone type:** mathematical scope clarification and path-tree split, followed by Lean
formalization of the exact contribution in `ma11b_principal.lean`. No Type-II estimate is claimed.
The former single `unstarted` node "Principal-character main term" combined exact character
accounting, a proved house-growth input, and an optional analytic GRH issue. Those are now separate.

## 1. Principal exact contribution

**Status: verified; on-path when used in the signed bridge.**

For the principal character `χ₀`, one has `χ₀(s)=1` on units and `χ₀(s)=0` on nonunits, with
`χ₀(-1)=1`. Hence

```text
Pχ₀ = Σ_{N/2<s<N, (s,N)=1} Λ(s),
Dχ₀ = Σ_{m,n>U, 2mn<N, (mn,N)=1} a_m·Λ(n).
```

Its contribution to `S_N` is exactly `Dχ₀·Pχ₀`, and its normalized contribution to the Type-II sum is
`Dχ₀·Pχ₀/φ(N)`. Here `Dχ₀` is signed, while `Pχ₀` is real and nonnegative. No nonprincipal GRH bound
is needed for this accounting.

This exact algebraic package is formalized in `ma11b_principal.lean`: `principal_apply`,
`principal_neg_one`, `Pchi_one_eq_sum_filter`, `Pchi_one_eq_sum_real`, `Pchi_one_real_nonneg`,
`star_Pchi_one`, `Dchi_one_eq_sum_filter`, `Dchi_one_eq_sum_real`, `principal_term_eq`,
`charCorrelation_split_principal`, and `unitTypeII_eq_principal_add_rest`. The module compiles under
the pinned Lean 4.36.0 / Mathlib snapshot with zero `sorry`, and `lake build ATG` succeeds. The key
declarations use only `[propext, Classical.choice, Quot.sound]`.

## 2. Principal house growth

**Status: verified for the Bertrand lower bound; on-path when used in a house estimate.**

MA11-B's kernel-checked `norm_Pchi_one_ge` proves, for even `N≥4`,

```text
|Pχ₀| ≥ log(N/2).
```

Thus any admitted direction atom with shared house `e^H` forces `e^H≥log(N/2)`. The stronger
`Pχ₀∼N/2` follows by the standard Chebyshev/prime-number-theorem estimate, with the nonunit prime
powers absorbed in the usual small error; that sharpening remains paper-level here.

This node does not assert the unproved geometric-grid `TP` containment from MA11-B3.

## 3. Principal-versus-nonprincipal analytic treatment

**Status: pending and conditional; off-path unless a proof actually uses this decomposition.**

Any argument applying nonprincipal GRH character bounds must separately handle the principal
character, including the principal `L`-function pole where relevant. The MA10 exact bridge itself does
not require such a decomposition. This optional analytic task must therefore not be presented as a
necessary unresolved obligation for every ATG route.

## 4. Resulting classification

```text
Principal-character main term                         pending, on-path
├── exact principal-character contribution           verified, on-path
├── principal house growth                           verified (Bertrand), on-path
└── principal/nonprincipal GRH analytic treatment    pending, conditional, off-path
```

The parent remains pending as an aggregate because the optional GRH component is still pending; the
exact algebraic and Bertrand house-growth components are both verified. No Type-II estimate,
character-atom construction, or
nonnegative-price grid-containment result is claimed. `ATG.json` is synchronized with this split. No
production module, trusted import list, or platform catalogue was changed.

---

# MA11.2.11 — split the quantitative use of exact vanishing

**Milestone type:** mathematical scope clarification and path-tree split. No new Lean declarations and
no Type-II estimate are claimed. The former node "Exact vanishing → quantitative `o(N)` smallness"
suggested a direct implication and mixed two distinct library mechanisms with two Goldbach-specific
obligations. Those are now separate.

## 1. Exact vanishing to a local magnitude estimate

**Status: verified generic library component; on-path.**

`norm_splitDot_step` (`Dual/SplitPowerLocal.lean:98`) converts the full line-vanishing family,
perturbation bound, degree eligibility, and gain hypotheses into

```text
‖splitDot f j a b‖ ≤ exp(n(D+F+4+H-(θ'-θ)P)).
```

This is a real quantitative estimate, but only after the entire local package is supplied. The source
result is checked in its own library environment; no cross-toolchain import is claimed.

## 2. Exact vanishing to root separation

**Status: verified generic library component; on-path as an alternative mechanism.**

`PairVanishes.far` (`Dual/SplitPowerLocal.lean:145`) uses order-zero vanishing and target nonvanishing
to exclude excessive proximity to an integral target. It is not the same statement as
`norm_splitDot_step`, and a proof need not use both. The parent node must not treat "separation" and
the local magnitude estimate as one interchangeable step.

## 3. Goldbach local admissibility and budget

> **Status update (MA14):** this aggregate mixed several independently falsifiable obligations and was
> too coarse for a single positive resolution. It is now split, for the MA4 root-degree candidate left
> open by MA13, into the algebraic/readout core, perturbation and proximity, target/`TP`
> admissibility, full line vanishing and degree eligibility, and the normalized fixed-`N` budget. The
> explicit literal-character product candidate remains dead by MA13; other encodings are not covered
> by this route-specific split.

**Status: open; on-path; split in MA14.**

This node requires the actual perturbation `e`, its size bound, the full line-vanishing family,
atom/target admissibility, degree eligibility, proximity `P`, and a normalized negative exponent
sufficient for the signed Goldbach readout. The corrected MA11.1 §3 calculation supplies conditional
obstructions, not this package. The invalid `max` budget inference remains withdrawn.

## 4. Uniform little-`o` assembly

> **Scope update (MA14):** the normalization `n(n-1)φ(N)` below is that of the character bridge, not
> a universal normalization for every encoding. The root-degree route must use its exact finite-`r`
> readout normalization, including `r²` and any ordered-support factor. Its root-approximation error,
> uniform or diagonal choice of parameters, nonunit reflected error, and final epsilon quantifiers
> remain in this node, outside the fixed-`N` local package.

**Status: open; on-path.**

This node requires uniformity in `N` and every auxiliary parameter, any diagonal choice of `n`, `r`,
or proximity parameters, normalization by `n(n-1)φ(N)`, absorption of the nonunit reflected error
`R_N`, and the quantifier order

```text
∀ ε>0, ∃ N₀, ∀ N≥N₀, |rawTypeII N|≤εN
```

along the intended even targets. No interchange of limits or uniformity is supplied by the local
library estimates.

## 5. Resulting classification

```text
Quantitative use of exact vanishing                  pending, on-path
├── local magnitude estimate                         verified (library), on-path
├── root-separation alternative                      verified (library), on-path
├── Goldbach local admissibility and budget          pending, on-path
└── uniform little-o assembly                        pending, on-path
```

The parent is renamed from an apparent direct implication to "Quantitative use of exact vanishing."
Only the last two nodes are open Goldbach obligations; the two generic mechanisms are already
established. No Type-II estimate, probe existence, or grid-containment result is claimed.
`ATG.json` is synchronized with this split. No production module, trusted import list, or platform
catalogue was changed.

---

# MA11.2.12 — B3b: the wire-layout refutation of the geometric-grid containment

> **Status scope (MA11.2.13):** only the copied `posInstance` wire-layout package is refuted. Other
> layouts, lifts, prices, and growing character-grid instances remain open. B3c/B3d are blocked for
> this instance, not independently refuted. The B3b1/B3b2 split is recorded below.

**Milestone type:** kernel-checked negative resolution of MA11-B3b for the copied `posInstance`
(`ma11b3b_rank_cut.lean`, namespace `MA11B3b`, 46 declarations, 0 `sorry`, the three headline
declarations on `[propext, Classical.choice, Quot.sound]`), written against the **real** library
definitions. No `ShortSupply` witness for a nonconstant grid atom at the target cheap price, no general
containment at a nonnegative price, and no Type-II estimate are claimed.

## 1. What is checked, and against what

B3b asks for the real `TP` and `ShortSupply`, which exist only in `openai/math/lean`. The file
therefore imports the library's own modules

```text
OAI.NumberTheory.Transcendence.Tensor.Dual.Spec         (Atom, EntryLift, Multiplicity)
OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentSpec  (LaurentLift, LaurentMultiplicity)
OAI.NumberTheory.Transcendence.Tensor.Price.Basic       (Supply, ShortSupply, TP calculus)
OAI.NumberTheory.Transcendence.Tensor.Price.Width       (Width, tp_format)
OAI.NumberTheory.Transcendence.MatrixApprox.Factor      (rank_le_iff_factor, le_rank_iff_op)
```

and is checked with the library's pinned toolchain, Lean `v4.34.1` — not with the port's `v4.36.0`
snapshot. As in MA1, nothing is imported across the two. The check is

```text
cd ~/github.com/openai/math/lean
lake env lean <this repository>/ma11b3b_rank_cut.lean     # EXIT=0, no sorry
```

The instance is `posInstance` of MA11-B3a, copied with all of its source hypotheses: the wire layout
`posLayout` between two sites at distance `1` on the alphabet `Bool`, the identity lift, `w = 1`,
`g = 1/2`, `d = 1`, `h = 2`, `B = 100`, `θ = 0`, `W = 1`.

## 2. The cut bound

The obstruction is a rank bound across the two sites. Read a tensor on `posLayout.pow n` as a
`2^n × 2^n` matrix `matOf n U`, with rows the `s`-coordinates and columns the `t`-coordinates.

`exists_cut_factor` shows that a tensor supplied by a wire network `W` factors through the labels of
the wires crossing any cut `R` that separates the two sites:

```text
Supply (posLayout.pow n) U P,   s ∈ R,   t ∉ R
  ⟹  matOf n U = X · Y
      X : Matrix (Fin n → Bool) K ℂ,   Y : Matrix K (Fin n → Bool) ℂ
      card K = 2 ^ (Σ_{i crossing R} bits (W.alphabet i))            (card_crossing)
```

Auxiliary sites are allowed anywhere in the plane. The proof splits the wire labels into crossing
labels, labels internal to `R`, and labels internal to its complement (`labelEquiv`); the site-local
factors of `Res` on either side depend only on that side's data, so the internal labels are summed
out inside each factor. The conclusion is the usual "rank across a cut is bounded by the bond
dimension across the cut", in the exact form `rank_le_iff_factor` consumes.

## 3. A cheap cut exists

`exists_sphere_cut` exhibits a cut of small capacity. Among the `N` spheres of radius `k/N` around
the first site, one is crossed by wires of total bit size at most

```text
cost(W) + (Σ_i bits (W.alphabet i)) / N,
```

because a wire of length `ℓ` crosses at most `N·ℓ + 1` of the spheres (`card_grid_le`) and the two
endpoint distances from `s` differ by at most `ℓ`. Choosing `N` large gives `supply_factor`: for
every `δ > 0`,

```text
Supply (posLayout.pow n) U P   ⟹   matOf n U = X · Y   with   card K ≤ 2 ^ (P + δ).
```

This is the finite-`n` statement B3b asks for, read in the negative direction: a summand at price `P`
has `s`–`t` rank at most `2^(P+δ)`, whatever the network and its auxiliary sites.

## 4. The refutation

The grid atom `gridAtom(i) = 2^{i.1 ∧ i.2}` lies in `geomGrid (Bool × Bool) 1` (`gridAtom_mem`). Its
`n`-th tensor power is the matrix `[[1,1],[1,2]]^{⊗n}`, which is invertible, so `card_le_rank_tpow`
gives `2^n ≤ rank`. On the other hand `TP posLayout gridT (1/2)` at `ε = 1/8` would give a short sum
of at most `2^{n/8}` summands, each of rank at most `2^{(5/8+1/8)n}`, hence a matrix of rank at most
`2^{(7/8)n}`. Therefore

```text
¬ TP posLayout gridT (1/2)                                                (not_tp_gridT)
¬ ∀ a ∈ geomGrid (Bool × Bool) 1,
    TP posLayout ((idLift (Bool × Bool)).act (fun i => (a i : ℂ))) (1/2)    (not_B3bTarget)
¬ posInstance.containment                                                 (posInstance_not_containment)
```

The last statement is the B3b target for the amended instance of MA11.2.9 §5, read with the source's
own hypotheses. The singleton smoke test of B3a is unaffected: the all-ones atom has rank `1` and
stays cheap at price `1/2` (`posInstance_one_mem_cheapBase`), so the instance remains non-vacuous.

## 5. The general barrier

The same proof gives, for a wire layout `wire s t X` with `d = dist s t` and any tensor whose `s`–`t`
matrix is invertible over `ℂ`,

```text
TP (wire s t X) T p   ⟹   p ≥ d · bits X.
```

Only the `posInstance` case (`d = 1`, `X = Bool`, `T = gridT`) is formalized here. In particular the
non-local grid atoms — those whose `2 × 2` matrix has nonzero determinant, such as `2^{i.1 ∧ i.2}` —
cost the full wire price `w` on this layout, never `w − g`. This is why the scalar bound
`tensorSupply_geom_grid_le` could not be upgraded to a `ShortSupply` witness: the values of the
products are small, but the required summands are not cheap.

## 6. What this changes for B3b–B3d

B3b is resolved negatively, in the sense of MA11.2.8 §2: a layout-specific counterexample refutes the
proposed containment instance. B3c and B3d were stated conditionally on B3b, so for the amended
instance they have no input left. A revival would require a different instance — a different layout or
lift — and a fresh statement. Whether some nonconstant, growing character-grid instance admits a true
containment remains open. Degenerate `W=0` singleton containment already exists and is irrelevant to
the growing-grid application. The verified conditional composition of MA11-B4 keeps its hypotheses;
this counterexample supplies no nondegenerate growing instance satisfying its grid-containment premise.

## 7. Scope and caveats

* The refutation concerns the proposed containment instance, not the grid theorem MA11-B1, which is
  conditional on containment and is unaffected.
* It says nothing about `T_II(N)`, the character assembler, uniformity, or any layout other than the
  wire layout.
* The Lean file is verified with the library's toolchain; no port-toolchain (`v4.36.0`) artifact is
  claimed for it.
* `ATG.json`/`ATG.html` are not re-synchronized by this milestone: they still carry B3b as
  `unstarted`.

The path tree after this milestone:

```text
MA11-B3   actual cheap-locus containment                    split, off-path
├── B3a   exact instance and smoke tests                    verified (library toolchain), off-path
├── B3b   finite-n geometric-grid wire construction         split / pending, off-path
│   ├── B3b1  copied posInstance wire-layout package        dead / refuted, kernel-verified, off-path
│   └── B3b2  other nonconstant/growing instances           open, off-path
├── B3c   conjugates, lifts, and the TP limit               blocked for posInstance; open otherwise
└── B3d   growing character grids and B4 composition        blocked for posInstance; open otherwise
```

No production module, trusted import list, or platform catalogue was changed.

---

# MA11.2.13 — B3b status split: the copied wire instance is dead, other instances remain open

**Milestone type:** status/scope correction after independent audit of the rank-cut refutation. No new
Lean declarations and no Type-II estimate are claimed.

The B3b counterexample is accepted mathematically: the invertible `2×2` character grid matrix has full
rank `2^n` after tensoring, while the assumed `TP` price `1/2`, with `ε=1/8`, gives rank at most
`2^(7n/8)`. The cut factorization allows arbitrary auxiliary sites and arbitrary networks for the
short-sum summands. The three headline declarations compile against the real library with only the
standard axioms.

The status split is:

```text
MA11-B3b  finite-n geometric-grid containment              pending, off-path
├── B3b1  copied posInstance wire-layout package           dead, kernel-verified, off-path
└── B3b2  other nonconstant/growing instances              open, off-path
```

**B3b1** contains `not_tp_gridT`, `not_B3bTarget`, and `posInstance_not_containment`. Its
`MA11B3b.posInstance` is definitionally a copy of the B3a instance, not the same exported constant as
`MA11B3a.posInstance`; the mathematical transfer is immediate, but no shared-definition or bridge
theorem is claimed.

**B3b2** covers other layouts, lifts, prices, and nonconstant growing character grids. The rank-cut
argument does not apply to them without a fresh proof. Degenerate `W=0` singleton containment is
already available and does not resolve this nonconstant/growing question.

B3c and B3d are **blocked or inapplicable for the copied `posInstance` branch**, because its B3b
premise is false. They remain open or unstarted for other instances and are not independently
refuted. The general single-wire price barrier remains paper-level; only the `posInstance` case is
formalized in `ma11b3b_rank_cut.lean`.

This result does not alter B5b3. It would affect B5b3 only if that positive construction used the
same copied wire layout, identity lift, price `1/2`, and the implicated nonconstant grid atom or full
grid. Selected-atom admissibility otherwise remains open and on-path.

`ATG.json`/`ATG.html` are not synchronized by this documentation-only update. No production module,
trusted import list, or platform catalogue was changed.

---

# MA12 — the corrected product construction and the repeated-character normalized-budget no-go

**Milestone type:** paper-level mathematical construction and analytic proof, independently audited in
`ATG-probes-v2.tex` / `ATG-probes-v2.pdf`. No new Lean declarations and no Type-II estimate are
claimed. The v2 document supersedes the erroneous portions of `ATG-probes.tex`.

This milestone records genuine progress on Q4 and on a **restricted** form of Q5. The explicit B5
product algebra is repaired, and the repeated-character product family is closed negatively for the
stated normalized estimate. The original uniform Type-II problem and general Q5 remain open.

## 1. Correction of the pure-character terms

With `G(X)=Σ_χ χ(-1)X_χ²`, the correct identity is

```text
G(A+zB)=G(A)+2zS_N+z²G(B),   S_N=φ(N)·T^×(N).
```

The initial pure-zero assertions were false: Dirichlet orthogonality selects multiplicative
congruences for these terms. Exact counterexamples occur at `N=100` for `G(B)` and `N=160` for `G(A)`.
All v1 statements relying on pure zero vanishing are superseded.

For the product candidate, the exact degree-one readout is

```text
c·(2J(y)S_N+G(A)J₁),
```

so the intended normalization requires `G(A)J₁=0`. On the original reduced line, vanishing always
holds through degree `d-1`, holds through `d` exactly when `G(A)=0`, and holds through `d+1` exactly
when additionally `S_N=0`.

## 2. B5b1/B5b2 are paper-closed for the explicit changed-legs candidate

V2 gives a valid ordered product with no duplicated or lost support words. It also gives explicit
integral targets, nonvanishing criteria, and exact normalization factors.

To obtain the extra reduced-line degree, transform each nonreal conjugate pair by real and imaginary
coordinates, with the indicated sign on the imaginary `B` coordinate. The pure terms become signed
absolute squares and vanish by the correct additive interval argument, while the mixed correlation is
preserved:

```text
G(A♯)=G(B♯)=0,   [A♯,B♯]=S_N,
G(A♯+zB♯)=2zS_N.
```

The resulting product has `Q₁=2cρ^d S_N` and the full required reduced-line vanishing range for every
`d≥1`. Its target is nonzero, `H₁=0`, `H(0)=ρ^d≠0`, its coefficient height is one, and the house cost
satisfies `M♯≤√2·M`. With all character positions allowed and `ρ=1`, the readout factor is exactly
`n(n-1)`.

Thus:

* **B5b1 (product algebra): paper-closed for this explicit candidate.**
* **B5b2 (nondegeneracy and normalization): paper-closed for the same candidate.**

These are not Lean/kernel verification claims and do not assert normalized gain.

## 3. The signed arithmetic lower bound is repaired

V2 proves, by a paper-level circle-method argument,

```text
max_{2≤N≤X, 2|N} |T^×(N)| ≫ X^(3/5)/(log X)².
```

Consequently, `|T^×(N)|≫N^(3/5)/(log N)²` along an unbounded sequence of even `N`, with the same
statement for `|T(N)|` after absorbing the nonunit error.

The initial proof's absolute bound for the first complementary term was too large. V2 replaces it by
an exact moving-cutoff interval and samples each truncated exponential sum separately. This gives

```text
Σ_{α∈A} |I₀(α)| ≪ X^(8/5).
```

The remaining complementary term is `X^(19/10+o(1))`; both are `o(X²/log²X)`, so subtraction preserves
the prime lower bound. The final large-sieve maximization and nonunit-error passage were independently
checked. This is a paper proof, not a formalized theorem.

## 4. Restricted Q5: an unconditional normalized-budget no-go

For a nonzero probe, let `V` be the total ordered-word mass of its surviving collected monomials. Under
the exact local vanishing and size hypotheses, the normalized budget satisfies the support bound

```text
B ≥ exp(4n)/(n·3^(n-1)) · (L^n/V) · |T^×(N)|/N.
```

If every surviving monomial contains two occurrences of some common character letter, then

```text
V ≤ C(n,2)·φ(N)·L^(n-2).
```

The resulting prefactor has a strictly positive infimum over all `n≥2`, including when `n` varies with
`N`. Combining this with §3 and `φ(N)≫N/log N` gives an absolute `c₀>0` and an unbounded sequence of
even `N` on which every probe in this repeated-character support class has

```text
B ≥ c₀·N^(3/5)/(log N)^3.
```

Therefore no choice of probes in this class can certify little-`o` through the displayed normalized
estimate at all sufficiently large even `N`. The conclusion covers arbitrary admissible perturbations,
ordered tensor representations, and products `GJ`, including separators depending on character letters.
It does not apply to unrelated support patterns or sharper estimates.

The separate fixed-character-leg bound (6), including its `φ(N)N` and `φ(N)log N` scale and rescaling
conclusions, was also checked and is correct: it retains the alphabet factor `L²`. An earlier audit
objection that omitted `L²` was withdrawn.

## 5. Consequences for the B5b split

* **B5b1 and B5b2:** paper-closed as described in §2.
* **B5b3:** the literal selected-atom admissibility task is not closed. `qbar` integrality and
  all-conjugate lifted `TP` are not supplied. Independently, §4 rules out uniform normalized gain for
  this repeated-character product family through the stated estimate.
* **B5b4:** no positive uniform assembly exists for this failed family through that estimate. V2 does
  supply a paper-level conditional infimum/diagonal-assembly criterion, including nonunit-error
  absorption, but this is not a Goldbach little-`o` theorem.

Thus the **B5 product route is closed negatively for the normalized-gain purpose**, while
selected-atom routes outside that support class remain open. General Q5 is not resolved.

## 6. Independent analytic results

The uniform identity

```text
2T(N)=R_2(N)-N·𝔖(N)+O_J(N(log N)^(-J))
```

and the almost-all polylogarithmic exceptional-set upper bound were independently audited without
mathematical error. Their singular-series normalization, Bombieri–Vinogradov ranges, major/minor arcs,
and exception counts are consistent. They are independent of the probe no-go and do not supply the
missing uniform minor-arc bound needed for binary Goldbach.

## 7. Verification and scope

`ATG-probes-v2.tex` compiles successfully and produces a 15-page PDF. Independent audits covered the
pure identities, product and changed-leg constructions, normalized support bounds, repaired signed
lower bound, and independent analytic results. No new Lean verification is claimed.

Nothing here proves or disproves `T_II(N)=o(N)` in general, supplies an arithmetic-admissible positive
probe, or settles unrestricted Q5. `ATG.json`/`ATG.html` are not synchronized by this documentation
update. No production module, trusted import list, or platform catalogue was changed.

---

# MA13 — MA11-B5b3 is refuted for the explicit product candidate

**Milestone type:** disproof of a pending node. Paper-level argument (Hermite–Lindemann / Baker plus
an elementary fixed-`N` budget computation), with the algebraic core formalized in
`ma13_b5b3_admissibility.lean` (namespace `B1B1Port.MA13`, no `sorry`, every printed declaration
`[propext, Classical.choice, Quot.sound]`). No Type-II estimate is claimed.

This milestone closes MA11-B5b3, which MA11.2.7 left `pending` and MA12 §5 recorded as "the literal
selected-atom admissibility task is not closed". The literal task is not merely unproved: for the
explicit product candidate it is **false**, and its budget half has no gain at any fixed `N`.

## 1. Verdict

B5b3 asks, for the explicit product candidate, for four things. The answers are:

| B5b3 obligation | answer |
|---|---|
| `qbar` integrality of the selected atoms | **impossible** — the reflected leg has a transcendental coordinate at every even `N ≥ 4` (§2) |
| `IsTarget` representation and all-conjugate lifted `TP` | **moot** — `Atom` cannot be formed for this leg at all, so no `TP` instance is even statable |
| proximity vector `e` and its size bound | supplied: `e = (0,ρ)`, `‖e‖∞ = ρ = exp(H−P)` (§3) |
| norm-step parameters, strict gain, normalized readout bound | **computed exactly, and it is `≫ 1`** at every even `N ≥ N₀`, uniformly in every admissible parameter (§3) |

Consequently B5b3 and B5b4 are **closed negatively for the explicit product candidate**. B5b1 and
B5b2 remain exactly as MA12 §2 records them — valid algebraic statements about the changed-legs
product — but they no longer feed a positive route. The B5b product route is therefore dead **for
the literal character legs**, and the surviving selected-atom route is the MA4 root-degree encoding,
which is not covered by either this refutation or MA12's repeated-character no-go (§4).

## 2. The integrality obligation is false, not open

The framework's `Atom` (`Dual/Spec.lean:37`) is a structure over a map `T : I → qbar`; its first
field is `integral (i : I) : IsIntegral ℤ (T i)`. The explicit product candidate of MA11.2.7 uses
the MA10 legs `a(χ) = D_χ`, `b(χ) = conj P_χ` on `I = Chars ⊕ {1}`, and the MA12 changed legs keep
every real character unchanged (`ATG-probes-v2.tex` page 12: "Keep the entries of real characters
unchanged"), so in both cases the coordinate of the reflected leg at the principal character is
`conj P_χ₀ = P_χ₀`.

**Proposition 2.1.** For every even `N ≥ 4` there is an integer `m_N ≥ 2` with

```latex
P_{\chi_0}(N)=\sum_{\substack{N/2<s<N\\(s,N)=1}}\Lambda(s)=\log m_N .
```

Indeed `Λ(s) = log(minFac s)` on prime powers and `0` otherwise, so the sum is the logarithm of the
product of the primes occurring as bases of prime powers in `(N/2,N)` coprime to `N`. Bertrand's
postulate gives a prime `p` with `N/2 < p ≤ N`; `N` even and `N ≥ 4` is not prime, so `p < N`, and
then `p ∤ N` (otherwise `N ≥ 2p > N`). Hence `p` occurs in the product and `m_N ≥ p ≥ 2`.
This is kernel-checked: `Pchi_principal`, `reflectedUnitMass_eq_log`, `exists_prime_reflected`,
`two_le_reflectedUnitProd`, `bridgeB_principal`.

**Proposition 2.2 (Hermite–Lindemann).** For an integer `m ≥ 2`, `log m` is transcendental over `ℚ`.
Indeed `log m ≠ 0` and `exp(log m) = m` is algebraic, whereas `exp` of a nonzero algebraic number is
transcendental.

**Corollary 2.3.** For every even `N ≥ 4` the principal-character coordinate of the reflected leg is
transcendental, hence is not the image of any element of `qbar = algebraicClosure ℚ ℂ` under the
canonical inclusion. Therefore there is **no** `T : I → qbar` whose coordinates are those of the
reflected leg, and a fortiori no `T` satisfying the `Atom` integrality field. This is formalized as
`no_qbar_lift_bridgeB`, `no_atom_integral_bridgeB`, and the packaged
`ma13_reflected_leg_not_qbar`, which takes as its only hypothesis the classical statement
`∀ m ≥ 2, log m` transcendental.

Two remarks complete the picture.

* **No accidental cancellation.** MA2 §2 and MA8 §5 left open whether the aggregated coordinates
  could cancel to an algebraic number. Baker's theorem on linear forms in logarithms settles it:

  ```latex
  D_\chi=\sum_p\gamma_{p,\chi}\log p,\qquad
  \overline{P_\chi}=\sum_p\delta_{p,\chi}\log p,
  \qquad \gamma_{p,\chi},\delta_{p,\chi}\in\mathbb Z[\zeta_N],
  ```

  so **every coordinate of the literal legs is either exactly `0` or transcendental**. The MA12
  changed legs `√2·Re B_χ`, `−√2·Im B_χ` are algebraic linear combinations of the same forms, so the
  same conclusion holds for them. Since the principal-character coordinate is nonzero, the
  `Atom` integrality obligation fails; Baker is needed only to say that *all* nonzero coordinates
  fail, while the single principal coordinate (which is what refutes B5b3) needs only
  Hermite–Lindemann.

* **The B5a separator also cannot be built at that coordinate.** MA11.2.3's reduced-locus probe
  takes `q = minpoly ℤ (a k)`, which requires `a k` to be an algebraic integer. At the
  principal-character coordinate no nonzero integer polynomial vanishes at all. This is formalized
  as `no_separator_poly` / `ma13_no_separator`. Scope: this blocks the separator at *that*
  coordinate only. A separator on the fresh coordinate is still available — MA12's monomial
  `J(y)=y_u^d` needs no algebraicity there — so this bullet constrains the reduced-locus route
  rather than closing it; the `Atom` obstruction of Corollary 2.3 is the decisive one.

The only non-elementary input is a classical transcendence theorem that Mathlib does not contain;
it is stated as an explicit hypothesis in the Lean file, and everything else is kernel-checked.

## 3. The fixed-`N` budget leaves no gain

For the explicit changed-legs candidate the admissible parameters are forced up to the free
parameters `(n, γ, ρ)`:

```text
I = Chars ⊕ {u},  L = φ(N)+1,  D = log(φ(N)+1),  F = 0,  H = log M,
M = max(1, ‖A♯‖∞, ‖B♯‖∞),  P = log(M/ρ),  e = (0,ρ),
n = d+2 ≥ 3,  θ = 1/n,  θ' = (d+1−γ)/n,  0 < γ < d (the paper writes 0 < γ ≤ 1, which is
  automatic for d ≥ 2),  0 < ρ ≤ 1,
K = 2cρ^d with c = C(n,2) (all placements) or c = 1 (concatenation).
```

Here `θ' n < d+1` is exactly the reduced-line vanishing range
`P_f(a♯−e+z(b♯+te)) = 2cρ^d t^d z^{d+1} S_N`, and `θ n ≥ 1` is degree-one eligibility. With
`λ = n(θ'−θ) = d−γ`, `norm_splitDot_step` gives `|T^×(N)|/N ≤ B` with

```latex
\mathcal B=\frac{\exp\!\bigl(n(D+F+4+H)\bigr)\,\delta^{\lambda}}{|K|\,\varphi(N)\,N}
=\frac{(\varphi(N)+1)^n e^{4n} M^{2+\gamma}}{n(n-1)\,\rho^{\gamma}\,\varphi(N)\,N}.
```

This is MA12's (3); the point here is that it can be minimized explicitly.

**The strict gain and a small bound are in direct conflict.** B5b3 also asks for the strict gain
`D+F+4+H < (θ'−θ)P`. With the parameters above it is equivalent to

```latex
\log(1/\rho)\ >\ \frac{d+2}{d-\gamma}\bigl(\log(\varphi(N)+1)+4\bigr)
+\frac{2+\gamma}{d-\gamma}\log M ,
```

so `ρ` must be exponentially small in `φ(N)` and polynomially small in `M`. But `B` contains
`ρ^{−γ}`, so making the strict gain hold only makes `B` larger. There is no parameter regime in
which both the strict gain and `B ≤ ε` hold: the optimum computed below lies at `ρ = 1`, where the
strict gain fails by a wide margin, and the strict-gain regime is strictly worse for the bound.

**Proposition 3.1.** For every even `N ≥ 4` with `S_N ≠ 0` (equivalently `T^×(N) ≠ 0`; otherwise the
readout itself vanishes and the node is vacuous) and every admissible `(n,γ,ρ)`,

```latex
\mathcal B\ \ge\ \frac{(\varphi(N)+1)^n e^{4n}M^2}{n(n-1)\,\varphi(N)\,N}
\ \ge\ \frac{e^{4n}h^{n-2}M^2}{n(n-1)\,N}
\ \ge\ \frac{e^{12}}{6}\cdot\frac{hM^2}{N},
\qquad h=\varphi(N)\ge 1 .
```

The first bound is the **exact infimum** over `(γ,ρ)`: as a function of `ρ` the quantity
`M^{2+γ}/ρ^γ` is decreasing while `ρ ≤ M` and, if `ρ > 1` is allowed, the admissible `M` becomes
`max(M,ρ)` and the expression is increasing in `ρ` beyond that point; the optimum is therefore
`M^{2+γ}/ρ^γ = M²`. With the paper's constraint `ρ ≤ 1 ≤ M` the same value is approached by
`ρ = 1` and `γ ↓ 0`. The second inequality uses `(h+1)^n/h ≥ h^{n−1}`, the third `n ≥ 3`.

**Corollary 3.2.** The principal-character coordinate gives `M ≥ P_χ₀(N)`, so:

* by the prime number theorem, `Σ_{N/2<s<N}Λ(s) = N/2 + o(N)`, and the nonunit powers of primes
  dividing `N` cost at most `Σ_{p|N} log p ≤ log N`, hence `P_χ₀(N) = N/2 + o(N)`, `M ≥ cN`, and

  ```latex
  \mathcal B\ \ge\ \frac{e^{12}c^2}{6}\,N\ \longrightarrow\ \infty ;
  ```

* even without the prime number theorem, Bertrand gives `M ≥ log(N/2)`, and the standard
  `φ(N) ≫ N/log log N` gives `B ≫ e^{12}(log N)²/(log log N) → ∞`.

In both versions the bound is `≥ 1` for all sufficiently large even `N`, **uniformly in the copy
number `n` and in every auxiliary parameter**. For instance at `N = 1000`, `n = 3`, `γ = 1`, `ρ = 1`
the formula gives `B > 5·10^14`.

So the "decisive test" of B5b3 — whether the separator's coefficient height and readout
normalization leave any genuine gain — has a negative answer at every fixed `N`: the normalized
readout bound is not small, it is unbounded. This does not replace MA12 §4, which covers *arbitrary*
admissible perturbations at the price of the deep signed lower bound and therefore only along an
unbounded subsequence. It complements it by carrying out the fixed-`N` computation that B5b3
actually asks for, with no arithmetic input beyond the size of a single coordinate: the format cost
`(φ(N)+1)^n` and the leg size `M^n` are both large, while the readout normalization
`|K| = 2cρ^d ≤ 2c` is bounded.

## 4. Scope: what this does and does not close

* **Closed.** MA11-B5b3 for the explicit product candidate, and with it MA11-B5b4 for that
  candidate. The literal character legs (original or changed) can never be `qbar`-valued, so the
  `Atom` package — integrality, house, all-conjugate `TP`, and the `IsTarget` format that goes with
  it — cannot be instantiated for the bridge legs.

* **Not closed.**
  1. The MA4 **root-degree repair**: the atoms `q^{1/r}−1`, `p^{1/r}−1` are algebraic integers with
     the proved house bound (`ma4_root_degree.lean`); its index type `Q ⊕ P ⊕ {1}` contains no
     character letters at all and its support words carry one `Q` and one `P` coordinate, so
     MA12's repeated-character support bound does not apply; and its readout `A_r` is only
     asymptotically `T^×/r²`. So neither MA12's support no-go nor this refutation applies to it.
     Its `TP`-cheapness, proximity, and MA5's sharp budget remain open.
  2. Any other algebraic encoding of the signed character correlation, and any probe whose
     vanishing is obtained without the framework's `Atom`/`TP` package. (Note that
     `norm_splitDot_step` itself does not require integrality; the obstruction is specifically the
     `Atom`/`TP`/`IsTarget` package that B5b3 asks for.)
  3. The Type-II estimate itself. Nothing here touches `T_II(N)=o(N)`, and no statement about
     `rawTypeII` or about the principal-character main term is made.

* **Relation to MA12 §4.** The repeated-character normalized-budget no-go remains valid and
  unchanged. MA13 does not use it: the two refutations are independent, and MA13's is a fixed-`N`
  statement.

## 5. Verification and scope

`ma13_b5b3_admissibility.lean` compiles under Lean 4.36.0 / Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; `lake build ATG` succeeds and all printed declarations
use only `[propext, Classical.choice, Quot.sound]`. The paper-level inputs are Hermite–Lindemann
(used only through the explicit hypothesis), Baker's theorem (used only for the "all nonzero
coordinates" remark), Bertrand's postulate (kernel-checked), and the prime number theorem or the
standard totient lower bound (used only in Corollary 3.2, in the two alternative forms displayed).

`ATG.json`/`ATG.html` are not synchronized by this documentation update; the tree node
`ma11-b5b3-admissibility-fixed-budget` should become `dead` for the explicit product candidate, with
the root-degree selected-atom route split off as a separate node. No production module, trusted
import list, or platform catalogue was changed.

---

# MA14 — node-sized split of Goldbach local admissibility and the fixed-`N` budget

**Milestone type:** mathematical scope clarification and path-tree split. No new Lean declarations and
no Type-II estimate are claimed. All verification labels below are inherited from the cited earlier
milestones; this milestone does not rerun or enlarge them.

MA11.2.11 §3 asked one node to supply the perturbation, its size, full line vanishing, atom and target
admissibility, degree eligibility, proximity, and a normalized Goldbach estimate. That is the whole
fixed-`N` joint local package rather than a node-sized theorem. Its components have different inputs
and can fail independently: MA13, for example, refutes both the integrality and the numerical budget
of the explicit product candidate. This milestone separates the obligations without claiming that
their constructions are independent or that any open component has been solved.

## 1. Route scope and the exact theorem boundary

The split is scoped to the **ordered pair-supported `f=M` root-degree candidate** of MA4–MA7. MA13
closes the explicit literal-character product candidate and explicitly leaves this root-degree repair
open. Non-pair-supported probes, other algebraic encodings, and arguments avoiding the
`Atom`/`TP`/`IsTarget` package remain outside this split; none is hereby closed.

It is also important not to ascribe extra hypotheses to the generic local theorem. The source
`norm_splitDot_step` requires the format and coefficient bounds, entry houses, `0≤P`, the perturbation
bound, the full line-vanishing family when `P>0`, and degree eligibility. It does **not** itself require
`Atom`, `IsTarget`, or `TP`. Those conditions enter when the selected-atom assembler is used to supply
vanishing. Consequently L3 below is on-path for that implementation, but a direct proof of the same
`hvan` package without the assembler could bypass it, as MA13 §4 already observes.

The former aggregate is therefore renamed for this branch:

```text
Root-degree pair-supported local admissibility and fixed-N budget    pending, on-path
```

“Fixed-`N`” also means fixed finite encoding parameters for the local estimate. No diagonal choice or
uniformity in `N` is included in L1–L5. L1 recalls the fixed-`N` root limit only as an exact readout
identity; no quantitative use of that limit is included, and L5's conclusion is strictly finite-`r`.

## 2. L1 — algebraic atoms, houses, and the exact readout

**Status: verified in the stated scope; on-path.**

L1 collects only the existing positive algebraic core from `ma4_root_degree.lean`:

* `q^(1/r)−1` and `p^(1/r)−1` are algebraic integers, with the proved all-conjugates house bound and
  the MA5 additive-constant correction;
* the pair-supported split-power and `splitDot` evaluations give the finite double sum `A_r`;
* for fixed finite data, `r²A_r→T^×` as `r→∞`;
* for the general-`n` ordered-pair convention, the exact readout includes the `n(n-1)` placement
  normalization recorded in MA6.

This node does not supply `IsTarget`, `TP`, a perturbation, `hvan`, a useful coefficient-height rate,
or uniformity. In particular, the explicit bridge functional `f=M` is not known to be `0/±1`-valued,
and the generic assembler's existential probe is not known to equal that functional or to have its
support. The corrected MA7 Branch-2 coefficient identities remain independently audited paper-level
results; L1 does not relabel them as new kernel-checked declarations.

## 3. L2 — Branch-2 perturbation and proximity certificate

**Status: pending; on-path.**

For the surviving ordered-pair model, specify the actual perturbation `e` and numerical data `H,P`,
and prove the exact local size package:

```text
‖a i‖ ≤ exp H,   ‖b i‖ ≤ exp H,
0 ≤ P,           ‖e i‖ ≤ exp(H-P).
```

The intended nondegenerate gain branch also needs `P>0`, since that is what activates the full `hvan`
hypothesis of `norm_splitDot_step`. The construction must identify every base, direction, and
perturbed-line atom later used by L3 and L4.

The existing branch analysis narrows but does not discharge this task. MA6 closes Branch 1
(`e(1)=1`) analytically because `P≤H` leaves a positive Archimedean exponent, including under the
studied padding rescaling. Corrected MA7 leaves Branch 2 (`e(1)≠1`) open at `R=1`. MA4/MA5's proximity
calculation, including the conditional bound `P>4L_N/(n-4)` under the current assembler constraints,
is a necessary test, not a construction of `e` and not a sufficient budget theorem.

## 4. L3 — target representation and selected-atom `TP` admissibility

**Status: unstarted as a complete Goldbach package; on-path for the assembler implementation.**

Once L2 fixes the selected configurations, supply the arithmetic admissibility needed by the intended
assembler:

* the actual integral target and its `IsTarget` representation;
* the format, house, and price hypotheses for the selected base and direction atoms;
* all-conjugate and prescribed-lift `TP` for every selected and perturbed-line atom whose vanishing is
  to be obtained from the assembler;
* the auxiliary layout, lift, price, and evaluation parameters needed to state a fixed-`N` instance;
  their asymptotic uniformity remains outside this node.

Integrality and house bounds from L1 do not imply `TP`. The zero atom's cheapness is likewise
irrelevant to the required nonconstant root atoms. This node references the existing open
`root-tp-cheap` obligation rather than duplicating it, and it does not assume the refuted
`posInstance` geometric-grid containment or any general grid containment.

A direct non-assembler proof of L4 could avoid this node altogether. Conversely, completing L3 without
L4 would supply admissible atoms but no Goldbach estimate.

## 5. L4 — full line vanishing and degree/rate eligibility

> **Status update (MA14.3):** L4 is closed positively, but only through a degenerate base atom:
> the perturbation `e(q)=α_q`, `e(p)=1`, `e(1)=δ≠1` makes `a−e` vanish on both root coordinates, so
> the whole line-vanishing family holds for every `M`, `N`, `r` and `δ`, and the eligibility bullets
> hold at `n=5`, `θ=1/5`, `θ'=11/50`. The node is verified, but it does not unblock L3 (the direction
> atoms stay nonconstant root atoms) or L5 (the proximity it forces is `O(1)`); see MA14.3.

**Status: pending; on-path.**

For the **same probe and legs used by L1's readout**, prove the complete local vanishing package:

* `PairVanishes f θ' (a-e) (b+t•e)` for every scalar `t` in the `P>0` branch, not merely order-zero
  vanishing at one selected pair;
* degree-one eligibility `1≤θn`;
* a positive gain `Δ=θ'-θ>0` for the intended saving;
* if the current assembler is invoked, its additional numerical restrictions, including MA5's `n>4`
  and `θ'<1/4`, rather than treating those as restrictions on abstract `norm_splitDot_step`.

The actual line polynomials and the MA3 factor test are mandatory checks. For Branch 2 with nonzero
`A_r`, corrected MA7 excludes `R≥2` and reduces the surviving `R=1` order-zero/one conditions to
`A=B` together with `A₀=E₀=0`. Its abstract nonzero-target example shows that these algebraic
identities do not force the readout to vanish. It does not supply L2's size bounds, L3's arithmetic
admissibility, or L5's numerical gain.

L2 and L4 may require a joint construction: choosing `e` determines the line polynomials, while the
vanishing conditions constrain `e`. The split separates the deliverables, not a circular dependency
into an unsupported linear proof order.

## 6. L5 — strict gain and the normalized fixed-`N` readout bound

**Status: pending as a positive Branch-2 package; conditional on the components actually used from
L1–L4; on-path.**

Instantiate the full Archimedean exponent

```text
n(D+F+4+H-ΔP),   Δ=θ'-θ,
```

with the actual index format, coefficient height, root houses, and proximity. The estimate must:

* prove `hD`, `hf`, `ha`, and `hb` for the same data, without setting `F=0` by assertion;
* establish a genuinely negative exponent, with `D+F+4+H<ΔP` as the strict raw-gain test;
* track the exact finite-`r` readout normalization, including `r²`, any `n(n-1)` ordered-support
  factor, and every additional divisor or rescaling;
* conclude an explicit finite-`N`, finite-`r` upper bound on the normalized readout, with all
  remaining parameters visible.

Strict raw gain alone is not enough: the subsequent normalization can erase it. Conversely, the
MA4/MA5 format-dominated lower bounds and the corrected MA11.1 §3 calculations are necessary or
conditional obstructions, not a positive L5 package. MA6's negative budget for Branch 1 and MA13's
negative budget for the explicit character product do not decide Branch 2.

The output of L5 is only a conditional local magnitude bound. It is not a little-`o` theorem and does
not permit an interchange of the `r` and `N` limits.

## 7. Resulting classification and the uniform-assembly boundary

```text
Root-degree pair-supported local admissibility and fixed-N budget   pending, on-path
├── L1  algebraic atoms, houses, and exact readout                  verified (scoped), on-path
├── L2  Branch-2 perturbation and proximity certificate             pending, on-path
├── L3  target and selected-atom TP admissibility                   unstarted, conditional/on-path
├── L4  full line vanishing and degree/rate eligibility             pending, on-path
└── L5  strict gain and normalized fixed-N readout bound            pending, conditional/on-path
```

L5 depends on L1, L2, L4, and on L3 exactly when the assembler supplies the vanishing. L2 and L4 can
be developed together but must be checked and reported separately. Existing root-degree nodes such as
`root-atoms`, `root-bridge-limit`, `ma5-budget`, `branch2`, and `root-tp-cheap` should be referenced
when the viewer is synchronized, rather than copied into a second independent subtree.

MA11.2.11 §4 remains the separate uniform-assembly obligation. It must combine an L5 family with the
root-approximation error, the MA5 uniform two-variable or diagonal criterion, controlled thresholds,
the actual readout normalization, absorption of the nonunit reflected error `R_N`, and the final
`∀ε>0` quantifier order. The existing `root-uniform-diagonal` node is part of that continuation. No
fixed-`N` local bound by itself discharges it.

`ATG.json`/`ATG.html` are not synchronized by this documentation-only update. When they are updated,
`exact-zero-goldbach-local` should become the route-scoped parent above or link to it explicitly, with
cross-references to the existing root-degree nodes and no duplication of B5b3/B5b4. No Type-II
estimate, compatible probe existence, selected-atom `TP`, proximity construction, or uniform
little-`o` conclusion is claimed. No production module, trusted import list, or platform catalogue
was changed.

---

# MA14.1 — the Branch-2 perturbation certificate: exact conditions, proximity obstruction, and the closure of L2

**Milestone type:** paper-level exact coefficient computation and analytic no-go, with an independent
exact symbolic check (`sympy`, recomputed from the definitions of `splitPower`/`splitDot`) and a
numerical evaluation on the actual Goldbach incidence matrix. No new Lean declaration, no
kernel-checked statement, and no Type-II estimate are claimed. This milestone supersedes the
`pending` status of MA14 §3 (L2) and the L2 line of the MA14 §7 classification.

MA14 §3 left L2 open as "the actual perturbation `e` and numerical data `H,P`, with the exact local
size package". Attempting to discharge it gives a two-sided answer that must be read exactly:

* the four displayed size inequalities **are** satisfiable with `P>0`, but only vacuously: the
  perturbation that satisfies them forces the readout itself to vanish, so it cannot serve L4;
* every perturbation that L4 can actually use satisfies an exact bilinear identity that forces
  `house(e) ≳ 1`, hence `P ≤ H − O(1)`, while L5 needs `P > 4 log N`. Branch 2 is therefore closed
  analytically, exactly as MA6 closed Branch 1.

The scope is the ordered pair-supported `f=M` root-degree candidate of MA14 §1, in Branch 2:
`I = Q ⊕ P ⊕ {1}`, `a(q)=α_q=q^(1/r)−1`, `a(p)=a(1)=1`, `b(q)=b(1)=0`, `b(p)=β_p=p^(1/r)−1`, `f=M_qp`
on each of the `n(n−1)` ordered tuples carrying one `q`, one `p` and `n−2` unit coordinates, and
`e(q)=ε_q`, `e(p)=η_p`, `e(1)=δ≠1`, with `U=1−δ≠0` and `C=n(n−1)`.

## 1. The literal size package is satisfiable, and vacuous

The four inequalities of MA14 §3 are exactly the hypotheses `ha`, `hb`, `hP`, `he` of
`norm_splitDot_step` at the Archimedean place. They are discharged by

```text
H = log(N^(1/r) + 1),   e(1) = 1/2,   e(Q) = e(P) = 0,   P = H + log 2 > 0
```

because the MA5 all-conjugate house bound gives `house(a_i), house(b_i) ≤ N^(1/r)+1 = exp H`, and
`house(e_i) ≤ 1/2 = exp(H−P)`. But this `e` has `B := Σ M_qp β_p ε_q = 0`, so the MA7 §1 root
condition `A = B` becomes `A_r = 0`: the certificate exists only when the target has already
vanished. As a proximity certificate for a nonzero target, the literal package is empty.

## 2. Exact Branch-2 conditions with `e(P)` free

MA6 and MA7 set `e(P)=0`. Keeping `η_p` free, the exact perturbed-line coefficients at `(a−e, b+t·e)`
are

```text
J₀ = C·U^(n−2)·Σ_{q,p} M_qp (α_q − ε_q)(1 − η_p)

J₁ = C·U^(n−2)·Σ_{q,p} M_qp β_p (α_q − ε_q)
   + C·t·U^(n−3)·[ U·Σ_{q,p} M_qp ( ε_q(1−η_p) + (α_q−ε_q)η_p )
                    + (n−2)·δ·Σ_{q,p} M_qp (α_q−ε_q)(1−η_p) ]
```

`R=1` is forced in Branch 2 exactly as in MA7 §1: degree-one eligibility gives `θ'n > θn ≥ 1`, so
`R=⌊θ'n⌋ ≥ 1`; MA3's Lemma 2 forces `(1+u)^R ∣ h₁`; and with `A_r ≠ 0` and `δ ≠ 1` the factor
`(1+u)` occurs exactly once in `h₁(u)=C(1+uδ)^(n−2)(A+uB)`, so `R=1`, i.e. `1 ≤ θ'n < 2`. The full
`hvan` family is therefore `J₀ = J₁ = 0` for every scalar `t`, which is exactly

```text
(I)    Σ_{q,p} M_qp (α_q − ε_q)(1 − η_p)                      = 0
(II)   Σ_{q,p} M_qp [ ε_q(1−η_p) + (α_q−ε_q) η_p ]            = 0
(III)  Σ_{q,p} M_qp β_p (α_q − ε_q)                           = 0
```

Adding (I) and (II) collapses to one identity, which is the content of this milestone:

```text
A₀ := Σ_q m_q α_q  =  Σ_{q,p} M_qp ε_q η_p ,        m_q := Σ_p M_qp
```

Two consequences follow immediately.

* **MA7's conditions are the `η=0` specialization.** With `e(P)=0`, (I) and (II) reduce to
  `A₀ = E₀ = 0`, and (III) to `A = B`, which is MA7 §3. So MA7's `A₀ = E₀ = 0` is not the general
  Branch-2 condition; it is the special case in which the perturbation does not move the `P`
  coordinates.
* **The MA7 §3 abstract counterexample is not evidence for the actual `M`.** It uses one `q` with
  weights `M = 1, −1`, i.e. row sum `m_q = 0`, which is exactly what makes `A₀ = 0` possible. For the
  Goldbach matrix the row sums do not vanish (see §6).

## 3. The proximity obstruction

For `r ≥ 2` and distinct primes, `{q^(1/r)} ∪ {1}` is linearly independent over `ℚ`, so

```text
A₀ = 0   ⟺   m_q = 0 for every q
```

i.e. `A₀ = 0` is a condition on the Goldbach incidence matrix alone, independent of `e`. When
`A₀ ≠ 0`, the identity of §2 forces `η ≠ 0` and, in the house (all-conjugate) reading,

```text
house(e)²  ≥  house(A₀) / S_M ,          S_M := Σ_{q,p} |M_qp|
```

Averaging over the conjugates `q^(1/r) ↦ ζ^(k_q) q^(1/r)` of `ℚ(q^(1/r) : q ∈ Q)` gives the rigorous
lower bound

```text
house(A₀)²  ≥  Σ_q m_q² q^(2/r) + ( Σ_q m_q )²
```

and therefore

```text
house(e)  ≥  ( Σ_q m_q² q^(2/r) + (Σ_q m_q)² )^(1/4) / sqrt(S_M)
```

The elementary mass bound

```text
S_M  ≤  Σ_{m,n > U, 2mn < N} |a_m|  ≤  (N/2)·Σ_{m ≤ N} d(m)/m  ≤  (N/2)·(1 + log N)²
```

is enough for the budget. Note that no lower bound on the target `A_r` is used anywhere: the
obstruction comes from the row sums, not from the readout.

## 4. The budget: Branch 2 cannot reach a negative exponent

With `H ≤ log 2 + (log N)/r`, `D ≥ log(card I) ≥ log N − log log N − O(1)` (reflected primes, PNT),
`F ≥ 0`, `Δ = θ'−θ < 1/4` (MA5 §2, assembler range) and the §3 bound,

```text
P   ≤ H − log house(e) ≤ (1/r + 1/2)·log N + O(log log N)
Δ·P ≤ (1/8 + 1/(4r))·log N + O(log log N)
```

while MA5.2 §1 requires, for the same data,

```text
Δ·P ≥ (1 − 1/n + 1/r)·log N − log log N + O(1)  ≥  1.8·log N − O(log log N)   (n ≥ 5)
```

The gap is about `1.4·log N` and grows with `N`. Equivalently, the Archimedean exponent of
`norm_splitDot_step` stays positive:

```text
E = D + F + 4 + H − Δ·P  ≥  (7/8 + 3/(4r))·log N − O(log log N)  >  0
```

so the bound on `|splitDot f 1 a b|` is `exp(n·E) ≫ N`. This is MA6 §3's Branch-1 no-go, now for
Branch 2.

## 5. The assembler route gives an unconditional `P ≤ H`

If L3 supplies `hvan` through the current assembler, the closure needs no arithmetic input at all.
`Multiplicity.lift` requires the base and direction atoms to satisfy `Atom`, whose `integral` field is
`IsIntegral ℤ`. The base atom of the `hvan` family is `a − e`, and `a = a_r` is integral by L1, so

```text
e = a − (a − e)  is a nonzero algebraic integer
```

and any nonzero algebraic integer has house at least `1` (its norm is a nonzero integer). Hence
`exp(H−P) ≥ house(e_i) ≥ 1` for a nonzero entry, i.e. `P ≤ H`, and MA6 §3 applies verbatim:

```text
E = D + F + 4 + H − Δ·P ≥ D + F + 4 + (1−Δ)·H ≥ D + F + 4 + (3/4)·H > 0
```

**Scope caveat.** This uses the all-conjugate (house) reading of the size package, which is the
reading used by MA4–MA7 and by the MA5.2 value of `H`. `norm_splitDot_step` itself is per-place, and
the library's `PairVanishes.far` is stated at a single embedding, where an algebraic integer may have
absolute value below `1`; in that reading §5 does not apply and the argument of §3–§4 is the one that
carries the weight.

## 6. Numerical evaluation on the actual incidence matrix

`M_qp` was rebuilt from the MA3 §1 formula with `U = ⌊N^(1/5)⌋`, `a_m = Σ_{d|m, d>U} μ(d)`,
`X = N/2`, and validated against the exact bridge identity
`Σ_{q,p} M_qp·log q·log p = Σ_{k<N/2, (N−k,N)=1} c_k·Λ(N−k)` with `c_k = Σ_{mn=k, m,n>U} a_m Λ(n)`
(relative error `≤ 1.3·10^(−15)` at `N = 200, 1000, 2000, 8000, 20000`). At every tested even `N`
**no row sum vanishes**; this also holds under the alternative convention `a_m = μ(m)`.

```text
   N     r   |Q|   |P|    S_M   zero rows  house(A₀)≥  house(e)≥   P ≤ H−log   L5 needs (n=5)  (n→∞)
   200    2     8    12     28       0         43.8      1.251      2.49        190.0       41.1
  1000    2    12    27     58       0         86.9      1.224      3.28        226.5       49.7
  2000    2    21    64    159       0        229.1      1.200      3.64        242.6       53.5
  8000    2    64   264    883       0       1206.3      1.169      4.35        275.3       61.1
 20000    2   107   590   1972       0       2684.1      1.167      4.81        297.2       66.2
 50000    2   239  1471   5564       0       7402.3      1.153      5.27        319.2       71.4
```

The last two columns are the MA5.2 proximity floors at `n=5` and in the large-`n` limit. The gap
widens with `N`. The conjugate enumeration at `r=2` confirms the §3 bound with room to spare (at
`N=2000`, `house(A₀)=739.5` against the proved `229.1`).

The system (I)–(III) was also solved explicitly. An L4-compatible `e` exists — for instance at
`N=2000`, `r=2`, `n=5` with `ε` supported on one `q` and `η` on two `p` — but it has `|e| = 26.9` at
the identity embedding, i.e. `P = 0.53`, which is already far below the L5 floor. Its all-conjugate
house was computed only at `N=200` and `N=500` (the `2^(|Q|+|P|)` conjugate enumeration is infeasible
at `N=2000`); there it is `6.0·10⁶` and `3.0·10⁶`, because the conjugates of the chosen denominator
`C_q` become small. The certificate exists only in the useless range, as the bound predicts.

## 7. Resulting status and what remains open

```text
Root-degree pair-supported local admissibility and fixed-N budget   pending, on-path
├── L1  algebraic atoms, houses, and exact readout                  verified (scoped), on-path
├── L2  Branch-2 perturbation and proximity certificate             closed (analytic no-go), off-path
├── L3  target and selected-atom TP admissibility                   unstarted, conditional/on-path
├── L4  full line vanishing and degree/rate eligibility             pending, on-path
└── L5  strict gain and normalized fixed-N readout bound            pending, conditional/on-path
```

> **Status update (MA14.3):** the L4 line of this classification is superseded. L4 is verified as a
> node (positive construction, kernel-checked against the real library), but only with a degenerate
> base atom and with an `O(1)` proximity, so the conclusion of this milestone — that the joint
> L2+L5 budget is unreachable — is unchanged. The "L4 and L5 stay formally open" bullet below
> should be read with that replacement. The L2 line is separately narrowed by MA14.2.

* **L2 is closed as a proximity certificate.** The literal size package remains satisfiable, but only
  vacuously; every L4-compatible perturbation has `P ≤ H − O(1)` in the house reading.
* **Both perturbation branches of this candidate are now closed for the fixed-`N` budget**: Branch 1
  by MA6, Branch 2 by this milestone — unconditionally in the assembler route (§5), and in the direct
  non-assembler route under the row-sum condition `m_q ≢ 0` (§3–§4).
* **L4 and L5 stay formally open as nodes, but are unreachable from L2 inside this model.** The exact
  `R=1` conditions (I)–(III) remain the correct L4 test; what fails is the L5 strict-gain test
  `D+F+4+H < ΔP` for every perturbation that can pass L4.
* **Not closed by this milestone.** Other encodings, non-pair-supported `f`, the character route of
  MA8–MA10, the B5b product route (separately closed by MA13), any argument that avoids the
  `Atom`/`TP`/`IsTarget` package with a different local estimate, and any route whose perturbation is
  not constrained by the ordered pair-supported readout.
* **The one genuinely open arithmetic input** is the row-sum nonvanishing `m_q = Σ_p M_qp ≢ 0` for the
  actual `M`. It is verified numerically for every tested even `N ≤ 50000` in both `a_m` conventions,
  but a general proof is a Goldbach-type nonvanishing statement (for the largest row `q` it reduces to
  primality of `N − (U+1)q` in a short interval) and is not supplied here.

## 8. Verification and scope

The model-level identities — the closed forms for `J₀`, `J₁`, `h₀`, `h₁`, the equivalence of full
`R=1` line vanishing with (I)–(III), and the identity `A₀ = Σ M_qp ε_q η_p` — are checked by an exact
symbolic computation that recomputes `splitDot` from the framework's own coefficient definition over
all ordered tuples of the support (`sympy`, exact radicals, `n=5`; the same method as MA6.1). They are
**not** kernel-checked. The linear independence of prime `r`-th roots is classical. The house bounds
of §3 are paper-level, with the `r=2` conjugate enumeration as a numerical cross-check. The
incidence-matrix computation is validated against the exact bridge identity, not against an
independent implementation of the MA3 §1 formula. MA5.3's published `ρ` values are not reproduced
exactly here: the alternative convention `a_m = μ(m)` reproduces them closely (`ρ = 2.91, 7.72, 1.68`
against the published `3.00, 8.04, 1.67` at `N=2000 r=2`, `N=50000 r=2`, `N=50000 r=4`), which suggests
a convention difference rather than a discrepancy in the argument; the conclusions of this milestone
hold in both conventions.

Scripts: `/tmp/opencode/ma14l2/verify_conditions.py` (symbolic identities),
`/tmp/opencode/ma14l2/incidence.py` and `validate.py` (incidence matrix, bridge check, row sums),
`/tmp/opencode/ma14l2/construct_e.py` and `house_e.py` (explicit L4-compatible perturbation and its
house). These are scratch files outside the repository.

`ATG.json`/`ATG.html` are not synchronized by this documentation-only update; the node
`ma14-l2-perturbation-proximity` should become `closed`/`dead` for the ordered pair-supported `f=M`
root-degree candidate, with the row-sum condition and the per-place reading recorded as the two scope
qualifiers. No production module, trusted import list, or platform catalogue was changed.

---

# MA14.2 — independent audit of MA14.1: the house/assembler no-go and the unresolved per-place claim

**Milestone type:** independent paper-level mathematical audit. No new Lean declaration, kernel-checked
statement, numerical claim, or Type-II estimate is introduced. This audit checks the MA14.1 formulas,
re-derives the decisive inequalities, and reruns the cited symbolic and sample numerical scripts. It
supersedes neither the valid algebra nor the assembler/house no-go, but it narrows the claimed closure
of the direct non-assembler route.

## 1. Verdict

MA14.1 is **not correct at the full scope claimed**. Its exact Branch-2 coefficient computation is
sound, and its no-go is valid for the current assembler under the all-conjugate house reading. The
claimed direct, single-place/non-assembler closure is not established: the argument substitutes a lower
bound on `house(A₀)` for a lower bound on `|A₀|` at the embedding used by `norm_splitDot_step`.
There is also a numerical typo in the budget display, and the summary asserts stronger proximity bounds
than the preceding sections prove.

The corrected conclusion is therefore scope-dependent rather than a blanket closure of L2:

* **current assembler plus global house size:** closed, with no row-sum input needed;
* **direct non-assembler route plus global house size:** the conditional no-go is salvageable after the
  repair in §4 below, still assuming a nonzero row sum;
* **generic single-place `norm_splitDot_step`:** not closed by MA14.1.

## 2. The exact Branch-2 algebra checks out

The formulas for `J₀`, `J₁`, and `h₁`, the equivalence of full `R=1` line vanishing with MA14.1's
conditions (I)–(III), and the bilinear identity

```latex
A_0=\sum_{q,p}M_{qp}\varepsilon_q\eta_p
```

are correct. For nonzero `A` and `δ≠1`, the affine factor occurs exactly once in `h₁`, so `R≥2` is
impossible and `R=1` is forced. The conjugate-averaging inequality for `house(A₀)` and the elementary
upper bound on `S_M` are also valid in the all-conjugate setting.

The symbolic script `/tmp/opencode/ma14l2/verify_conditions.py` was rerun and confirmed the displayed
coefficient identities. The sample constructions and incidence calculations in `construct_e.py` and
`incidence.py` also reproduced their reported outputs. These checks support the algebra; they do not
repair the separate embedding issue below.

## 3. The decisive gap: a house bound does not control the selected place

At a fixed embedding `σ`, the generic local theorem assumes only

```latex
\max_i|\sigma(e_i)|\leq e^{H-P}.
```

The bilinear identity then gives

```latex
|\sigma(A_0)|
 \leq S_M\,\max_i|\sigma(e_i)|^2.
```

MA14.1 §3, however, proves a lower bound for

```latex
\operatorname{house}(A_0)=\max_\tau|\tau(A_0)|,
```

not for `|σ(A₀)|` at the particular place where the norm estimate is being applied. These quantities
cannot be interchanged: a nonzero algebraic number may be small at one embedding and large at another.
Row-sum nonvanishing gives `A₀≠0`, but no quantitative lower bound at the selected embedding.

Likewise, the single-place hypothesis on `e` does not imply

```latex
\operatorname{house}(e)\leq e^{H-P}.
```

Consequently MA14.1 §5's scope caveat does not rescue the per-place reading. In particular, its
statement that §§3–4 "carry the weight" when §5 does not apply is unjustified: §§3–4 themselves use the
all-conjugate house estimate. A direct per-place closure requires a new selected-place lower bound for
`A₀`, or a different argument.

## 4. The direct proof uses assembler-only restrictions, but the house version is repairable

MA14.1 §4 uses `Δ<1/4` and `n≥5`. As MA14 §4 correctly records, these are restrictions of the current
assembler, not hypotheses of abstract `norm_splitDot_step`. They cannot simply be used in the claimed
direct non-assembler proof.

In the global house reading, this defect can be repaired. Nonzero `A` forces `R=1`, hence

```latex
1\leq\theta n<\theta'n<2,
\qquad\text{and therefore}\qquad
\Delta n<1.
```

The bridge has `n≥2`, so `Δ<1/2`. Combining this with MA14.1's house estimate gives, for the standard
root-size choice of `H`,

```latex
\Delta P
 \leq \left(\frac14+\frac{1}{2r}\right)\log N
     +O(\log\log N),
```

and therefore

```latex
E=D+F+4+H-\Delta P
 \geq \left(\frac34+\frac{1}{2r}\right)\log N
      -O(\log\log N)>0
```

for sufficiently large `N`. This repairs the conditional direct no-go **in the house reading**, without
assuming `n≥5` or the assembler's `Δ<1/4`. It does not address the single-place gap in §3.

## 5. The displayed budget comparison contains a numerical error

The MA14.1 §4 assertion

```text
(1 − 1/n + 1/r)·log N ≥ 1.8·log N    (n ≥ 5)
```

is false. For example, at `n=5` and `r=2`, the coefficient is `1−1/5+1/2=1.3`. The valid lower
coefficient for `n≥5` is `4/5+1/r`, not `1.8`.

This error does not reverse the assembler/house no-go: the preceding upper bound on `ΔP` remains much
smaller than the required lower bound. It does invalidate the displayed `1.8` comparison and the
unqualified statement that the gap is universally about `1.4·log N`.

## 6. The summary's proximity statements are stronger than the proofs

Using only a nonzero integral row sum, the MA14.1 §3 bounds imply

```latex
\operatorname{house}(e)
 \gtrsim N^{-1/2}(\log N)^{-1},
```

rather than the opening claim `house(e) ≳ 1`. Correspondingly, §§3–4 yield only

```latex
P\leq H+\frac12\log N+O(\log\log N).
```

They do not prove a constant-order improvement `P≤H−O(1)`. The assembler argument in §5 proves
`house(e)≥1` and `P≤H`, also without a constant-order improvement. Numerical observations that the
computed lower bounds are near or above one are not a general proof of the stronger asymptotic claim.

## 7. Corrected status and required qualification

The defensible status table is:

```text
Branch-2 perturbation and proximity certificate
├── current assembler, global house reading       closed (analytic no-go)
├── direct non-assembler, global house reading    conditional no-go; proof repaired in MA14.2 §4
│                                                 and still subject to row-sum nonvanishing
└── generic selected-place local estimate         not closed by MA14.1
```

> **Status update (MA14.4–MA14.5):** the useful generic selected-place estimate is settled by two
> complementary results. Condition (III) gives `A_r=Σ_q C_q ε_q` at the selected place, so a readout that
> is not already target-small supplies its own proximity bound. This bypasses `A₀`, row-sum nonvanishing,
> and the house/place gap, and proves the fixed-`r` raw-exponent no-go and a uniform-in-`r`
> normalized-target no-go. The stronger uniform-in-`r` raw no-go is nevertheless **false**: MA14.5 gives
> an exact fixed-`N` perturbation family with `max_i|e_i|=Θ(r^(−1/2))`, hence `P=½log r+O(1)` and
> eventually negative raw exponent. Its `r²`-normalized bound still grows, exactly as MA14.4 predicts.
> MA14.1's stronger unconditional proximity bounds are not restored.

Thus MA14.1's blanket `closed`/`dead` classification and its statement that the direct non-assembler
route is closed merely under the row-sum condition must be narrowed. Recording "the per-place reading"
as a qualifier is not enough while the text asserts that §§3–4 cover that reading; they do not. Other
encodings and routes remain outside this audit, as they were outside MA14.1.

`ATG.json`/`ATG.html` are not synchronized by this documentation-only audit. No production module,
trusted import list, or platform catalogue was changed.

---

# MA14.3 — L4: full line vanishing and degree/rate eligibility, closed positively (degenerate base atom)

**Milestone type:** paper-level construction with an independent exact symbolic check (`sympy`,
recomputed from the definitions of `splitPower`/`splitDot`), an exact evaluation on the actual
Goldbach incidence matrix, and a kernel-checked proof of the vanishing statement against the real
library definitions (`openai/math`, Lean `v4.34.1`). No Type-II estimate is claimed. This milestone
supersedes the `pending` status of MA14 §5 (L4) and the L4 line of the MA14.1 §7 classification.

MA14.1 closed L2 as a proximity certificate and MA14.2 narrowed that closure; both treat L4 as
formally open. As a node in its own right, L4 is **not** open: its four deliverables are
simultaneously satisfiable in closed form, for every incidence matrix `M`, every `N`, every `r` and
every Branch-2 value of `δ`, with no arithmetic input at all. The construction is the Branch-2
analogue of MA6 §2's padding probe. MA6 pads the unit coordinate (Branch 1) and obtains vanishing to
order `n-3`; padding the two root coordinates instead yields exactly the surviving Branch-2 order
`R=1`.

The closure is positive but degenerate, and it changes nothing about the route: the base atom `a−e`
becomes the unit atom, and the proximity the construction forces is `O(1)`, far below what L5 needs.
L3 and L5 are untouched.

## 1. The construction

The scope is the ordered pair-supported `f=M` root-degree candidate of MA14 §1, in Branch 2, exactly
as in MA14.1: `I = Q ⊕ P ⊕ {1}`, `a(q)=α_q=q^(1/r)−1`, `a(p)=a(1)=1`, `b(q)=b(1)=0`,
`b(p)=β_p=p^(1/r)−1`, `f=M_qp` on each of the `n(n−1)` ordered tuples carrying one `q`, one `p` and
`n−2` unit coordinates, and `e(q)=ε_q`, `e(p)=η_p`, `e(1)=δ≠1`, with `U=1−δ≠0` and `C=n(n−1)`.

Set

```text
e(q) = ε_q = α_q,        e(p) = η_p = 1,        e(1) = δ ≠ 1.
```

Then `(a−e)(q) = (a−e)(p) = 0` and `(a−e)(1) = U`. On each supported ordered tuple the split-power
polynomial at `(a−e, b+t·e)` is

```text
G_(q,p,t)(z) = (z·t·α_q)·(z·(β_p+t))·(U+z·t·δ)^(n−2)
             = z²·t·α_q·(β_p+t)·(U+z·t·δ)^(n−2),
```

which is divisible by `z²`. Therefore

```text
splitDot f j (a−e) (b+t·e) = 0        for j = 0, 1 and every scalar t,
```

i.e. `PairVanishes f θ' (a−e) (b+t·e)` holds for every `t` whenever `1 ≤ θ'n < 2`. This is exactly the
`hvan` hypothesis of `norm_splitDot_step` (`Dual/SplitPowerLocal.lean`), and it holds unconditionally,
so in particular in the `P>0` branch. The identity is algebraic: it holds over every commutative ring,
hence at every place at once, which makes the closure independent of the per-place/house distinction
raised in MA14.2 §3.

In the MA14.1 §2 notation the three exact `R=1` conditions collapse termwise:

```text
(I)   Σ M_qp (α_q − ε_q)(1 − η_p) = 0            (every factor α_q − ε_q = 0)
(II)  Σ M_qp [ε_q(1−η_p) + (α_q−ε_q)η_p] = 0      (every term has a zero factor)
(III) Σ M_qp β_p (α_q − ε_q) = 0                  (every factor α_q − ε_q = 0)
```

and the MA14.1 §2 bilinear identity `A₀ = Σ M_qp ε_q η_p` becomes `A₀ = Σ M_qp α_q`, which is the
definition of `A₀`. No row-sum, nonvanishing or other arithmetic property of `M` is used.

## 2. Degree-one eligibility, positive gain, and the assembler restrictions

```text
n = 5,        θ = 1/5,        θ' = 11/50
```

gives simultaneously

* degree-one eligibility `1 ≤ θn = 1`, the `hj` hypothesis of `norm_splitDot_step` at the degree-one
  readout `j=1`;
* positive gain `Δ = θ'−θ = 1/50 > 0`;
* the assembler's numerical restrictions `n > 4` and `θ' < 1/4` (MA5 §2), together with the window
  `0 ≤ θ ≤ θ' ≤ 1/2`;
* the surviving order `R = ⌊θ'n⌋ = 1`, since `θ'n = 11/10 ∈ [1,2)`.

MA5 §2's rate inequality `2dθ'+400√θ' ≤ g/2 ≤ d/2` is satisfiable for this `θ'` by taking `d` large
(`d ≳ 3·10³`), which is the same content as MA5 §2's deduction `θ' < 1/4`.

## 3. The order is exactly `R=1`, and the MA3 factor test passes

The construction does not contradict MA7's exclusion of `R≥2`; it realizes the surviving order
exactly. The next coefficient is

```text
J₂(a−e, b+t·e) = C·U^(n−2)·t·(A_r + t·A₀),
```

which is not identically zero in `t` when `A_r ≠ 0`. The MA3 Lemma-2 divisibility test passes with

```text
h₀(u) = C·A₀·(1+uδ)^(n−2)·(1+u)²,        h₁(u) = C·A_r·(1+uδ)^(n−2)·(1+u),
```

so `(1+u)² | h₀` and `(1+u) | h₁`, as required at `R=1`, and `(1+u)` occurs exactly once in `h₁`
when `A_r ≠ 0` and `δ ≠ 1`.

## 4. The proximity this construction forces, and why L5 stays open

For this explicit `e`, `e = a` on `Q ⊕ P`, so the size package is computable rather than estimated.
Since `house(α_q) ≤ q^(1/r)+1`, the literal MA14 §3 size package holds with `H = log(N^(1/r)+1)` and

```latex
P\;\le\;\log\frac{N^{1/r}+1}{q_{\max}^{1/r}+1}\;>\;0,
```

because `q_max < N` in the model. The same `P` works at every embedding, since `|σ(e_i)| ≤ house(e_i)`;
the identity-embedding reading is slightly better, `P ≤ log((N^(1/r)+1)/(q_max^(1/r)−1))`. So the
`P>0` branch of `hvan` is nonempty and the vanishing family is genuinely active.

```text
   N     r   |Q|   |P|      A_r         A₀      P ≤ (house)   P ≤ (identity)
   200    2     8    12    −437.40     −42.14       0.84          1.20
  1000    2    12    27   −3288.53    −132.24       1.24          1.48
  2000    2    21    64  −14756.80    −421.48       1.39          1.58
```

That proximity is `O(1)`, so L5's strict raw-gain test fails by a wide margin: at `n=5` with
`θ ≥ 1/5` and `θ' < 1/4` one has `Δ < 1/20`, hence `Δ·P < 0.07` at `N=2000`, while the format term
alone is `D ≥ log(card I) ≥ log N − log log N − O(1) ≈ 5.6`. The Archimedean exponent
`E = D+F+4+H−ΔP` stays positive and `norm_splitDot_step` is vacuous for this data. This is consistent
with MA14.1's no-go and with MA14.2's narrowing of it; no claim is made here about the proximity of a
general L4-compatible perturbation.

## 5. Verification

* **Kernel-checked against the real library.** `ma14_l4.lean` (this repository) imports
  `OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerLocal` and is checked with the library's own
  toolchain, exactly as `ma11b3b_rank_cut.lean` is in MA11.2.12:

  ```text
  cd ~/github.com/openai/math/lean
  lake env lean ~/github.com/fuck-tencent/goldbach-atg/ma14_l4.lean      # EXIT=0, no sorry
  ```

  It proves `pairVanishes_of_two_zeros` (if the base atom vanishes at two distinct coordinates of
  every tuple in the support of `f`, then `PairVanishes f θ a b` for every `θ` with `θ·n < 2`),
  `pairVanishes_root_perturbation` (the scoped model), and the packaged statement `MA14_L4`:

  ```lean
  ∃ n θ θ' a b e, 1 ≤ θ * n ∧ 0 < θ' - θ ∧ 4 < n ∧ θ' < 1/4 ∧ 0 ≤ θ ∧ θ' ≤ 1/2
    ∧ 1 ≤ θ' * n ∧ θ' * n < 2 ∧
    ∀ t, PairVanishes (ordPairWeight M) θ' (a - e) (b + t • e)
  ```

  for arbitrary `M : Q → P → ℤ`, arbitrary `α`, `β`, `δ` and any commutative ring `K`. The three
  declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. Like
  `ma11b3b_rank_cut.lean`, the file must **not** be added to the port's `lakefile.toml` roots.

* **Exact symbolic check.** `verify_l4.py` recomputes `splitPower`/`splitDot` from their definitions
  over all ordered support tuples with a fully symbolic `M` (`n = 2…7`), and `gen_n_check.py` checks
  the general-`n` closed forms. The degenerate specialization gives `J₀ = J₁ = 0` identically in
  `t`, `J₂ = C·U^(n−2)·t·(A_r + t·A₀)`, and the displayed `h₀`, `h₁` factorizations.

* **Exact evaluation on the actual incidence matrix.** `check_real_matrix.py` (with `incidence.py`,
  the MA14.1 §6 construction copied into the repository) rebuilds `M` from the MA3 §1 formula and
  evaluates the construction in exact radical arithmetic at `N = 200, 1000, 2000`, `r = 2`, `n = 5`:
  `J₀ = J₁ = 0` exactly, `J₂` matches the displayed formula, and `A_r ≠ 0` throughout.

## 6. Scope: what this does and does not close

* **L4 is verified.** The full line-vanishing family and the degree/rate eligibility hold for the
  scoped candidate, in closed form, with no arithmetic input, and the vanishing part is
  kernel-checked against the library's own definitions.
* **The base atom is degenerate.** `a−e` is `0` on `Q ⊕ P` and `U` on the unit coordinate, i.e. the
  unit atom. L3 is therefore not bypassed: the direction atoms `b+t·e = (tα_q, β_p+t, tδ)` are
  nonconstant root atoms, so the open `root-tp-cheap` obligation still governs the assembler route,
  and no `TP` statement for the base atom at the required price is supplied here.
* **A nondegenerate L4 is a different question.** In `u_q = α_q − ε_q = (a−e)(q)` and
  `v_p = 1 − η_p = (a−e)(p)` the exact `R=1` conditions (I)–(III) become

  ```latex
  u\cdot B=0,\qquad u\cdot m+v\cdot d=0,\qquad u^{\mathsf T}Mv=0,
  ```

  with `B = Mβ`, `m = M·1` (the row sums) and `d = Mᵀα`: two linear equations and one bilinear
  equation. The degenerate solution is `u=v=0`; nondegenerate solutions exist numerically (MA14.1 §6)
  and under mild rank hypotheses, but a general proof for the actual `M` needs an arithmetic
  nonvanishing input of the kind MA14.1 §7 already flags. This milestone does not claim a
  nondegenerate L4.
* **Correction to MA14.1 §1.** Its statement that the four size inequalities are satisfiable with
  `P>0` "only vacuously … cannot serve L4" is too strong: the perturbation above satisfies them with
  `P>0`, keeps `A_r ≠ 0`, and does serve L4. The no-go conclusion of MA14.1 is unaffected.
* **Not touched.** L1, L2 (MA14.1, narrowed by MA14.2), L3, L5, and MA11.2.11 §4's uniform assembly.
  No Type-II estimate, no compatible-probe existence, no selected-atom `TP`, and no uniform little-`o`
  conclusion is claimed.

## 7. Resulting status

```text
Root-degree pair-supported local admissibility and fixed-N budget   pending, on-path
├── L1  algebraic atoms, houses, and exact readout                  verified (scoped), on-path
├── L2  Branch-2 perturbation and proximity certificate             closed (MA14.1); scope narrowed (MA14.2)
├── L3  target and selected-atom TP admissibility                   unstarted, conditional/on-path
├── L4  full line vanishing and degree/rate eligibility             verified (positive; degenerate base atom)
└── L5  strict gain and normalized fixed-N readout bound            pending, conditional/on-path
```

## 8. Files

`ma14_l4.lean` (kernel-checked vanishing statement, checked under `openai/math` `v4.34.1`),
`verify_l4.py` and `gen_n_check.py` (symbolic identities from the definitions), `check_real_matrix.py`
and `incidence.py` (exact evaluation on the actual incidence matrix; `incidence.py` is the MA14.1 §6
construction, copied here so the check runs inside the repository). All five live in this repository
next to the other `ma*.lean` milestone files.

`ATG.json`/`ATG.html` are not synchronized by this documentation-only update; the node
`ma14-l4-line-vanishing-degree-rate` should become `verified` for the ordered pair-supported `f=M`
root-degree candidate, with the degenerate base atom and the `O(1)` proximity recorded as scope
qualifiers. No production module, trusted import list, or platform catalogue was changed.

<!--
Independent L4 review, 2026-12-19:

Verdict: the positive L4 closure is mathematically sound for the scoped ordered pair-supported
root-degree model, exactly with the stated degenerate-base-atom qualification. On every supported
tuple, (a-e) vanishes at the distinct Q and P coordinates, so the split-power polynomial has a z^2
factor and J0=J1=0 termwise for every t. At n=5, theta=1/5, theta'=11/50, PairVanishes requires
precisely these two degrees; theta*n=1, theta'*n=11/10, and theta'-theta=1/50>0. The assembler rate
is also simultaneously satisfiable: d=g=h=4000 gives 2d*theta'+400*sqrt(theta') <= 1960 < 2000=g/2.
Degeneracy does not invalidate the literal L4 node, which imposes no nondegeneracy or L5 budget
condition. A nondegenerate or budget-useful L4 remains unproved, and L3 remains open.

Verification performed: ma14_l4.lean compiled successfully against the real openai/math definitions
under Lean 4.34.1, with no sorry and only propext, Classical.choice, and Quot.sound reported as
axioms. verify_l4.py, gen_n_check.py, and check_real_matrix.py also passed their displayed checks.
The assembler rate and MA3 factor test are paper/symbolic checks, not declarations in ma14_l4.lean.
The new rootA/rootB/ordPairWeight model matches the older L1 definitions by inspection, but no
kernel-checked equality currently links the two implementations; this is an integration gap, not a
flaw in the vanishing argument.

Minor documentation qualifications: in section 4, the size bound for e should explicitly choose
delta=0, as check_real_matrix.py does, or separately bound delta, since e(1)=delta. Also a-e is
(1-delta) times the unit atom and is literally the unit atom when delta=0. Neither point affects
the L4 vanishing, degree, gain, or rate conclusions.
-->

---

# MA14.4 — L2c: the selected-place no-go follows from the readout equation

**Milestone type:** paper-level proof with a kernel-checked algebraic budget core. No new repository Lean
declaration, numerical claim, or Type-II estimate is introduced. This supersedes the open status of
MA14.2 §§3 and 7 for the intended useful local estimate.
It does not restore MA14.1's stronger unconditional proximity bounds.

The missing selected-place lower bound for `A₀` is unnecessary. Condition (III) also expresses the
readout `A_r` itself through the perturbation. At any one Archimedean place, a nontrivially large readout
therefore bounds the permitted proximity. If the readout is already small, there is nothing for the local
estimate to prove. This dichotomy closes L2c without row-sum nonvanishing, a house bound on `e`, or the
assembler's numerical restrictions. It turns MA5.3's numerical `ρ=|A_r|/Σ_q|C_q|` test into an
analytic argument: strong cancellation in `ρ` matters only when the readout is already target-small.

## 1. Statement

Fix `ε>0`. There is an `N₀=N₀(ε)` such that, for every even `N≥N₀`, every finite `r≥1`, every
positive-gain ordered pair-supported Branch-2 perturbation satisfying the `R=1` line-vanishing
conditions, and every Archimedean embedding `σ`, the following dichotomy holds.

* Either
  ```latex
  |\sigma(A_r)|\leq \frac{\varepsilon N}{r^2},
  ```
  so the desired finite-`r` readout bound is already true; or
* the exponent `E_loc=D+F+4+H−ΔP` of `norm_splitDot_step` satisfies
  ```latex
  nE_{\mathrm{loc}}>\log\!\left(\frac{C\varepsilon N}{r^2}\right),
  \qquad C=n(n-1).
  ```
  Since `splitDot f 1 a b=C·A_r`, the theorem's upper bound is then strictly larger than the upper bound
  needed to conclude `|σ(A_r)|≤εN/r²`.

The second inequality is uniform in `r`, `n`, the place, and the perturbation. In particular, for fixed
`r` and `ε`, and all sufficiently large `N`, the nontrivial branch also has `E_loc>0`, because
`CεN/r²>1`. Thus the original fixed-`r` raw-exponent no-go is recovered at a single place.

## 2. The readout gives a one-place proximity bound

Suppress `σ` in the notation and put

```latex
C_q=\sum_p M_{qp}\beta_p,\qquad S_M=\sum_{q,p}|M_{qp}|.
```

Condition (III), namely `Σ M_qp β_p(α_q−ε_q)=0`, is exactly

```latex
A_r=\sum_q C_q\varepsilon_q.
```

At the selected place, `|β_p|≤p^(1/r)+1≤e^H` for the standard
`H=log(N^(1/r)+1)`. Hence `Σ_q |C_q|≤e^H S_M`. If `L=log|A_r|` (the zero-readout case is trivial), the
size hypothesis `max_q |ε_q|≤e^(H−P)` gives

```latex
L\leq \log S_M+2H-P,
\qquad\text{or equivalently}\qquad
P\leq \log S_M+2H-L.
```

This is a bound at the same place as `norm_splitDot_step`. No conjugate maximum and no lower bound on
`|σ(A₀)|` occurs.

Define the logarithmic target

```latex
T=\log N-2\log r+\log\varepsilon .
```

In the nontrivial branch `L>T`, the preceding inequality improves to

```latex
P<P_0:=\log S_M+2H-T.                                                (1)
```

## 3. Compare the local exponent with the normalized target

Nonzero `A_r` in Branch 2 forces `R=1`, exactly as in MA14.1 §2. Degree-one eligibility and `θ'n<2`
therefore give

```latex
0<\lambda:=n\Delta=n(\theta'-\theta)<1.                               (2)
```

This uses neither `n>4` nor the assembler's `Δ<1/4`. Write `X=D+F+4+H`. By (1),

```latex
nE_{\mathrm{loc}}=nX-\lambda P
>nX-\lambda P_0=:B.                                                   (3)
```

The required estimate for the unnormalised ordered-support readout `C·A_r` would be
`nE_loc≤T+log C`. But direct expansion gives the exact identity

```latex
\begin{aligned}
B-(T+\log C)
={}&(n-2\lambda)H+n(D+F+4)\\
&-\lambda\log S_M-(1-\lambda)T-\log C .
\end{aligned}                                                         (4)
```

The two existing format and mass estimates are all that remain:

```latex
D\geq \log N-\log\log N-O(1),
\qquad
S_M\leq \frac N2(1+\log N)^2.
```

Write `D≥log N−d_N`, where `d_N=log log N+O(1)`, and
`log S_M≤log N+κ_N`, where `κ_N=2log(1+log N)`. Since `r≥1`, one also has
`T≤log N+|log ε|`. Moreover `n≥2`, `0<λ<1`, `H≥0`, `F≥0`, and `log C≤n`. Substitution into (4)
and cancellation of the `λ·log N` terms yield

```latex
\begin{aligned}
B-(T+\log C)
\geq{}&(n-1)\log N-n d_N+3n\\
&-\kappa_N-|\log\varepsilon|.
\end{aligned}                                                         (5)
```

For large `N`, the right side is affine increasing in `n`, since its coefficient is
`log N−d_N+3>0`. Its minimum at `n=2` is
`log N−2d_N+6−κ_N−|log ε|`, which tends to infinity. This proves positivity uniformly in `n≥2`
and `r`, and hence proves the second branch of the statement. Combining (3) with `B>T+log C` gives
precisely

```latex
\exp(nE_{\mathrm{loc}})>\frac{C\varepsilon N}{r^2}.
```

For fixed `r,ε`, the right side is eventually greater than `1`, so `E_loc>0` as well.

## 4. What this closes, and what it does not

* **L2c is closed for the intended useful estimate.** A selected embedding with a very small
  `|σ(A₀)|` cannot evade the argument: if `|σ(A_r)|` is large, condition (III) itself forces the
  perturbation not to be too small; if `|σ(A_r)|` is small, the readout is already done.
* **No arithmetic input is needed.** Row-sum nonvanishing, `A₀≠0`, and all-conjugate lower bounds are
  bypassed. The argument also allows nonintegral and nonalgebraic perturbation entries in a normed-field
  instance, as long as the displayed line-vanishing identities hold.
* **The stronger proximity claims are not restored.** This is a no-go for a useful local readout bound,
  not a new proof of MA14.1's unconditional `P≤H+O(log N)` proximity bound for every L4-compatible
  perturbation. For extraordinarily large `r`, raw positivity of `E_loc` is in fact false: MA14.5
  constructs a fixed-`N` family with `E_loc→−∞`. The present argument still proves uniformly that the
  estimate cannot reach the normalized target.
* **Theorem boundary.** The scoped L4 package includes the line identities independently, including at
  `P=0`. If one starts only from the abstract hypotheses of `norm_splitDot_step`, `P=0` supplies no
  `hvan`, but then `E_loc=X` and the same format lower bound already rules out the target. The positive
  gain used in (3) is part of the stated L4 scope; allowing the degenerate `λ=0` only changes `>B` to
  `=B` and does not alter the conclusion.
* **The rest of the route is unchanged.** L3's atom/`TP` obligations remain open. MA14.3's positive but
  degenerate L4 construction remains valid and is consistent with this no-go. No Type-II estimate,
  uniform diagonal argument, or `T^×=o(N)` claim follows.

The budget identities and their weakening in (3)–(5) were checked symbolically in
`/tmp/opencode/ma14l2c/verify_budget.py`. The exact identity (4) and the real-variable weakening (5)
were also kernel-checked in `/tmp/opencode/ma14l2c/budget.lean` under Lean 4.36.0, with no `sorry` and
only `propext`, `Classical.choice`, and `Quot.sound` reported as axioms. The readout deduction, the
format and mass inputs, and the final asymptotic positivity remain paper-level; there is no numerical
component to this milestone.

`ATG.json`/`ATG.html` are not synchronized by this documentation-only update. The node
`ma14-l2-per-place` should become closed/dead for the ordered pair-supported candidate's useful
single-place local estimate, with the fixed-`r` raw-exponent conclusion and the uniform-in-`r`
normalized-target conclusion recorded separately. No production module, trusted import list, or
platform catalogue was changed.

---

# MA14.5 — sharpness: an exact selected-place perturbation with negative raw exponent

**Milestone type:** exact algebraic construction with an independent high-precision check. This is a
counterexample to the uniform-in-`r` selected-place/raw-budget no-go, not to MA14.4's normalized-target
no-go and not to the house or assembler no-go. No Type-II estimate is claimed.

MA14.4 leaves open whether the raw exponent can become negative when `N` is fixed and `r` grows. It can.
For the actual `N=200` Goldbach incidence matrix, at the identity embedding, there is an exact Branch-2
family satisfying (I)–(III), with `δ=0`, every row sum nonzero, `A_r≠0`, and

```latex
\max_i|e_i|=\Theta(r^{-1/2}),
\qquad
P=\tfrac12\log r+O(1).
```

Consequently any fixed positive gain gives `E_loc→−∞`. Nevertheless `nΔ<1` forces the subsequent
`r²`-normalized upper bound to grow like a positive power of `r`, so the useful normalized obstruction
is exactly as sharp as MA14.4 states.

## 1. An equivalent three-equation form

For arbitrary finite matrix data, put

```latex
m=M\mathbf1,\qquad c=M\beta,\qquad d=M^{\mathsf T}\alpha,
\qquad A_0=m\cdot\alpha,\qquad A_r=\alpha^{\mathsf T}M\beta .
```

The vanishing conditions are equivalent to

```latex
c\cdot\varepsilon=A_r,\qquad
\varepsilon^{\mathsf T}M\eta=A_0,\qquad
d\cdot\eta+m\cdot\varepsilon=2A_0.                                      (1)
```

Indeed, the first equation is (III), the second is the bilinear identity from (I)+(II), and the third is
(I) after using that bilinear identity. Then
`(II)=m·ε+d·η−2εᵀMη=0`, so all three original conditions hold.

## 2. The exact `O(r^(−1/2))` family

Let `λ=1/r` and `s=√λ`. Choose three row indices `R` and define `x`, supported on `R`, by

```latex
x_R=m_R\times(c_R/\lambda).
```

Thus `m·x=c·x=0` exactly. Choose two rows for which the limiting system below is nonsingular, and let
`z`, supported there, solve

```latex
(c/\lambda)\cdot z=A_r/\lambda^2,
\qquad
m\cdot z=2A_0/\lambda .
```

Define `ε=sx+λz`. Next put

```latex
W=x^{\mathsf T}M+s\,z^{\mathsf T}M.
```

Choose two columns for which the limiting system below is nonsingular, and let `y`, supported there,
solve

```latex
Wy=A_0/\lambda,
\qquad
(d/\lambda)\cdot y=0.
```

Finally set `η=sy` and `δ=0`. Direct substitution gives

```latex
c\cdot\varepsilon=A_r,\qquad
m\cdot\varepsilon=2A_0,\qquad
\varepsilon^{\mathsf T}M\eta=A_0,\qquad
d\cdot\eta=0,
```

so (1), and hence (I)–(III), hold exactly. There is no approximation in the perturbation itself.

To bound the coefficients, write `a_q=log q` and `b_p=log p`, and define

```latex
B=Mb,\qquad G=M^{\mathsf T}a,\qquad
\ell=m\cdot a,\qquad Q_*=a^{\mathsf T}Mb .
```

Then `c/λ→B`, `d/λ→G`, `A_0/λ→ℓ`, and `A_r/λ²→Q_*`. Also `x→x_0`, where
`x_{0,R}=m_R×B_R`, and `W→w_0=x_0ᵀM`. It suffices to verify:

1. `w_0≠0`, which also gives `x_0≠0`;
2. `ℓ≠0`.

Indeed, `x_0≠0` makes `m_R` and `B_R` independent, so some two-row minor defining `z` is nonzero.
For `y`, observe

```latex
w_0\cdot\mathbf1=x_0\cdot m=0,
\qquad
G\cdot\mathbf1=\ell\ne0.
```

If `w_0` were a scalar multiple of `G`, the first two facts would force `w_0=0`. Thus `w_0` and `G` are
independent and some two-column minor is nonzero. Continuity now makes fixed minors uniformly
nonsingular for all sufficiently large `r`, and `x,y,z=O(1)`. Therefore `ε,η=O(s)`.

The reverse order follows from the bilinear identity:

```latex
|A_0|\leq S_M\,\max_i|e_i|^2,
\qquad A_0\sim\lambda\ell .
```

Hence the construction actually has size `Θ(r^(−1/2))` at the identity place.

## 3. Exact certificate on the actual `N=200` matrix

For the literal MA3 §1 matrix at `N=200`, computed with the correct Möbius values, the row sums at
`q=3,7,11,13,17,23,29,31` are

```text
(-13, -4, -2, -1, -1, -1, -1, -1).
```

All nonzero matrix entries are negative. Thus every row sum is nonzero, `ℓ<0`, and `A_r<0` at the identity
embedding for every finite `r`, since `α_q,β_p>0`.

Take `R` to be the rows indexed by `q=3,7,11`. The component of `w_0` at `p=107` is exactly

```latex
\begin{aligned}
(w_0)_{107}={}&-4\log101+2\log109+2\log137\\
&+2\log151+2\log179-4\log167 .
\end{aligned}
```

If this vanished, exponentiation would give

```latex
109\cdot137\cdot151\cdot179=101^2\cdot167^2,
```

contrary to unique factorization. Hence `w_0≠0`, and both nondegeneracy conditions in §2 hold. This is an
exact certificate for the actual matrix, not a floating-point determinant test.

For comparison, `S_M=24`, `Σm_q=−24`, and `Σm_q²=194`. The MA14.1 house estimate therefore gives
`house(e)≥770^(1/4)/√24>1`, uniformly in `r`, while the selected-place size constructed above tends to
zero. There is no contradiction: the selected-place size does not control the other conjugates.

## 4. Raw gain and the normalized obstruction

With the standard `H=log(200^(1/r)+1)`, choose `P` by `e^(H−P)=max_i|e_i|`. Then

```latex
P=H-\log\max_i|e_i|=\tfrac12\log r+O(1).
```

For example, the eligible parameters `n=5`, `θ=1/5`, `θ'=11/50` have `Δ=1/50`, so

```latex
E_{\mathrm{loc}}=D+F+4+H-\Delta P
=O(1)-\frac1{100}\log r\longrightarrow-\infty .
```

Thus strict raw gain and a negative raw exponent really are possible at a selected place. But for any
fixed `n,Δ` in this family,

```latex
r^2\exp(nE_{\mathrm{loc}})
=\Theta\!\left(r^{\,2-n\Delta/2}\right).
```

Since `nΔ<1`, the exponent is greater than `3/2`; at `n=5,Δ=1/50` it is `1.95`. The root-limit
normalization therefore overwhelms the raw saving. This is precisely the normalized no-go proved in
MA14.4, and it prevents any Type-II conclusion from this construction.

## 5. Verification and resulting status

The identities in §§1–2 are exact algebra. The script
`/tmp/opencode/ma14l2c/check_construction_correct.py` independently rebuilds the literal matrix using
`/tmp/opencode/ma14l2c/incidence_correct.py`, checks the Möbius values, evaluates the construction at
100-digit precision, and verifies both the rearranged and original (I)–(III) residuals at the working
precision floor.

The repository's `incidence.py` is deliberately not used here: at the time of checking, its primality
sieve uses stride `p²` and it returns `μ(6)=−1` instead of `+1`. The independent scratch implementation
checks every Möbius value through `N` against `sympy`. Earlier numerical tables produced by the faulty
script should therefore be recomputed; neither MA14.4's proof nor the exact identities above depends on
those tables.

Representative corrected-matrix values are:

```text
    r          max_i |e_i|       P              A_r
  10^4         0.345314594      1.75671       −2.05979·10^(−6)
  10^6         0.0194271291     4.63423       −2.05907·10^(−10)
  10^8         0.00199344414    6.91104       −2.05907·10^(−14)
```

The final L2c verdict is therefore two-sided:

```text
Generic selected-place local estimate
├── fixed-r, sufficiently large N raw no-go              proved (MA14.4)
├── fixed-N, uniform-r raw no-go                         false (this exact family)
└── useful normalized target unless already true         no-go, uniform in r (MA14.4)
```

This does not refute the house/assembler obstruction, prove row-sum nonvanishing in general, supply
`TP`, or establish a Type-II estimate. `ATG.json`/`ATG.html` are not synchronized by this
documentation-only update; `ma14-l2-per-place` should record the raw-positive construction and the
normalized-target no-go separately rather than marking the whole selected-place question simply dead.
No production module, trusted import list, or platform catalogue was changed.

---

# MA14.6 — row-sum nonvanishing: the recorded strong form is false, and the input is void

**Milestone type:** exhaustive recomputation of the MA3 §1 incidence matrix with a correct Möbius
function (two independent implementations, every even `N ≤ 400000`), plus a paper-level corollary of
MA14.4's readout identity. No new Lean declaration, no kernel-checked statement, and no Type-II
estimate is claimed. This supersedes the row-sum line of MA14.1 §7 and MA14.2 §7, and the sentence
"Every row sum is still nonzero" in the independent MA14.4/MA14.5 review.

## 1. The recorded statement is false

The recorded input is `m_q = Σ_p M_qp ≢ 0` for every support row `q`. With the correct Möbius
values it fails from `N = 3128` on. At `N = 3128`, where `U = ⌊3128^{1/5}⌋ = 5`, the support has 30
rows, and the rows `q = 29, 31, 71, 101, 103` have row sum `0`.

For `U = 5` the only squarefree divisors `≤ U` are `1, 2, 3, 5`, so `a_m = −1 + [2|m] + [3|m] +
[5|m]`. Take `q = 71`. Since `71² > N/2`, only `ν = 1` is possible, and the admissible range is
`5 < m < 3128/142`, i.e. `m ∈ {6, …, 22}`. The values with `a_m ≠ 0` are:

```text
    m     a_m    N − 71m   factorisation
    6     +1      2702     2·7·193
    7     −1      2631     3·877
   10     +1      2418     2·3·13·31
   11     −1      2347     prime
   12     +1      2276     2²·569
   13     −1      2205     3²·5·7²
   15     +1      2063     prime
   17     −1      1921     17·113
   18     +1      1850     2·5²·37
   19     −1      1779     3·593
   20     +1      1708     2²·7·61
```

(`m = 8, 9, 14, 16, 21, 22` have `a_m = 0`.) Only `m = 11` and `m = 15` give an admissible prime
power, namely `3128 = 11·71 + 2347` and `3128 = 15·71 + 2063`, with `2347, 2063 ∤ 3128 = 2³·17·23`.
Hence `m_71 = a_11 + a_15 = −1 + 1 = 0`. The other vanishing rows are

```text
q = 29 :  11·29 + 53²,  15·29 + 2693,  29·29 + 2287,  45·29 + 1823   (a = −1, +1, −1, +1)
q = 31 :  15·31 + 2663, 19·31 + 2539, 45·31 + 1733, 49·31 + 1609    (a = +1, −1, +1, −1)
q = 101:  11·101 + 2017, 15·101 + 1613                              (a = −1, +1)
q = 103:  13·103 + 1789, 15·103 + 1583                              (a = −1, +1)
```

For every even `N < 3128` no row sum vanishes.

The cause is the faulty sieve already documented in the MA14.4/MA14.5 review: the repository's
`incidence.py` marks composites only as multiples of prime squares, so squarefree composites are
treated as primes. The MA14.1 §6 statement "at every tested even `N` no row sum vanishes … this
also holds under the alternative convention `a_m = μ(m)`" is therefore an artifact. The review's
corrected values at `N = 200, 1000, 2000` do have no zero rows, because the first zero row is at
`N = 3128`; its sentence "Every row sum is still nonzero" is true only on that sample.

Exhaustive statistics, standard convention `a_m = Σ_{d|m, d>U} μ(d)`, every even `N` with
`4 ≤ N ≤ 400000`:

```text
support rows (total over all N)                          133 840 587
rows with m_q = 0                                         16 510 389  (12.34%)
rows with exactly one contribution                        47 922 500  (35.81%)
first even N with a zero row                                    3128
even N (nonempty support) with all rows zero                  none
even N with empty support                     4,6,8,10,12,14,16,18,24,30,36,42,48,60,90,210
even N (nonempty support) with no all-negative row            none
even N (nonempty support) with no single-term row   56,108,156,228,280,770
even N (nonempty support) with Σ_q m_q = 0        37 values, first 161846
share of rows with m_q > 0 (N ≤ 100000)                      13.6%
```

Under the alternative convention `a_m = μ(m)` the first zero row is at `N = 244`, 13.14% of the
rows vanish, no even `N ≤ 400000` has all rows zero, and the same 16 values of `N` have empty
support.

## 2. The input is void

MA14.1 §3–§4 consumes `A₀ ≠ 0`, and `A₀ = 0 ⟺ m_q = 0` for every `q`, so the statement actually
needed was the weak form "some row sum is nonzero". MA14.4 §2 shows that even this is unnecessary:
condition (III) is exactly `A_r = Σ_q C_q ε_q`, with `C_q = Σ_p M_qp β_p`. Read in the all-conjugate
(house) setting, for every embedding `τ`,

```latex
|\tau(A_r)|\le\Bigl(\sum_q|\tau(C_q)|\Bigr)\max_q|\tau(\varepsilon_q)|,
\qquad
\sum_q|\tau(C_q)|\le\sum_{q,p}|M_{qp}|\,(p^{1/r}+1)\le S_M e^H ,
```

and therefore

```latex
\operatorname{house}(e)\ \ge\ \operatorname{house}(\varepsilon)
\ \ge\ \frac{\operatorname{house}(A_r)}{S_M e^H}
\ \ge\ \frac{1}{S_M e^H},
```

because `A_r = Σ_{q,p} M_qp α_q β_p` is a nonzero algebraic integer, so `house(A_r) ≥ 1`. The size
package `house(e_i) ≤ e^{H−P}` gives

```latex
P\ \le\ 2H+\log S_M
\ \le\ \Bigl(1+\frac2r\Bigr)\log N+2\log(1+\log N)+O(1),
```

and with the standing `D ≥ log N − log log N − O(1)` and `Δ < 1/2` (MA14.2 §4),

```latex
E=D+F+4+H-\Delta P
\ \ge\ \Bigl(1+\frac1r-\Delta\Bigl(1+\frac2r\Bigr)\Bigr)\log N-O(\log\log N)
\ \ge\ \tfrac12\log N-O(\log\log N)\ >\ 0 .
```

The direct non-assembler route in the house reading is therefore closed unconditionally. This bound
is weaker than MA14.1 §3's conditional `house(e) ≳ N^{-1/2}(log N)^{-1}` and than MA14.1 §5's
`house(e) ≥ 1` (assembler, where `e` is an algebraic integer), but it uses no arithmetic input
beyond the standing target nonvanishing `A_r ≠ 0`. It is MA14.4's inequality (1) with
`L = log|A_r|` replaced by `0` under the house reading.

## 3. The weak form: what is true, and the exact open statement

The weak form holds for every even `N ≤ 400000` with nonempty support, in both weight conventions.

**Lemma (top window).** Let `m* = min{m > U : a_m ≠ 0 and gcd(m,N) = 1}`. If `q` is a prime with
`q > U`, `N/(2(m*+1)) < q < N/(2m*)`, `q² ≥ N/(2(U+1))`, and `N − m*·q` prime, then row `q` has
exactly one contribution and `m_q = a_m* ≠ 0`.

*Proof.* A contribution to row `q` needs `m q^ν < N/2`. The third condition excludes `ν ≥ 2`. For
`ν = 1`, `q > N/(2(m*+1))` forces `m < N/(2q) < m*+1`, hence `m ≤ m*`. Every `m < m*` with
`a_m ≠ 0` has `gcd(m,N) > 1`; then `N − m q^ν` is divisible by `gcd(m,N)`, so it cannot be a prime
power `p^β` with `(p,N) = 1`. The value `m = m*` contributes exactly once. ∎

Thus the weak form follows from the two-linear-forms statement

> **(S)** For every sufficiently large even `N`, the interval `(N/(2(m*+1)), N/(2m*))` contains a
> prime `q` such that `N − m*·q` is prime.

With `m* = U + O(1)` (`m* − U ≤ 12` for every even `N ≤ 400000`) this is `N = m*·q + p` with
`q ≍ N^{4/5}/2` in an interval of length `≍ N^{3/5}` and `p ∈ (N/2, N/2 + N/(2(m*+1)))`, i.e. a
binary Goldbach problem with a prescribed multiplier `m* ≍ N^{1/5}`. Numerically (S) holds for
every even `N` with `170182 < N ≤ 400000`; there are 1176 failures below that, and the mean number
of admissible `q` grows from `3.5` (`N < 50000`) to `20.3` (`350000 ≤ N ≤ 400000`).

This statement is no longer an input to the route; it is recorded because it is the correct
content of the node after the refutation in §1.

## 4. Resulting status

```text
Row-sum nonvanishing (ma14-l2-rowsum-nonvanishing)
├── recorded strong form (every support row nonzero)   refuted (first at N = 3128; 12.3% of rows vanish)
├── weak form (some row sum nonzero)                   verified for every even N ≤ 400000; open in general
└── role as an input for L2b / L2c                     void (MA14.4 identity; house corollary in §2)
```

## 5. Verification and scope

The matrix was rebuilt twice independently (one implementation enumerating `m` then the prime
power `n = q^ν`, one enumerating `n` then `m` with vectorised lookups), and a third brute-force
implementation was used at `N = 3128`; all agree on every `N` compared (`200, 1000, 2000, 3128,
20000, 50000, 100000`). The certificate in §1 is checkable by hand. The `t⁰`-coefficient of `J₁`
was recomputed from the definitions of `splitPower`/`splitDot` symbolically and equals
`C·U^{n−2}·Σ_q C_q(α_q − ε_q)`, so (III) is necessary for every L4-compatible perturbation,
independently of `η`, `δ`, and the row sums. Nothing here is kernel-checked.

MA14.3's identities hold for every matrix `M` and are unaffected. The numerical tables of MA14.1 §6
and MA14.3 §4 remain the faulty ones, as the review already notes. No production module, trusted
import list, or platform catalogue was changed.

## 6. Files

Scratch scripts outside the repository, in `/tmp/opencode/rowsum/`: `rowsum_check.py` and
`brute.py` (reference and brute-force matrices), `scan.py` and `pscan.py` (exhaustive row-sum
scans), `stats.py`, `rowsign.py`, `parity.py`, `window2.py` (sign, parity, and top-window
statistics), `check_III.py` (symbolic `J₁` coefficient). The repository's `incidence.py` still
contains the faulty sieve and is not used by this milestone.

`ATG.json`/`ATG.html` are not synchronized by this documentation-only update; the node
`ma14-l2-rowsum-nonvanishing` should become dead for the recorded strong form, with the weak form
and the void-input status of §2 recorded as scope qualifiers.

<!--
Independent MA14.4 / MA14.5 review, 2026-12-19:

Verdict: both milestones are mathematically correct as written. MA14.4's budget chain (1)-(5) is an
exact identity followed by a valid uniform weakening, and MA14.5's O(r^(-1/2)) family satisfies
(I)-(III) exactly, with the claimed size, certificate, and normalization behaviour. Neither changes
any statement about Type-II estimates.

MA14.4. The exponent form matches the library: `norm_splitDot_step` (`Dual/SplitPowerLocal.lean:98`)
gives `‖splitDot f j a b‖ ≤ exp((c(D+F+4)+H-(θ'-θ)P)·n)` with `c=1` at an Archimedean place, and its
hypothesis `hj : j ≤ θ·n` is exactly the degree-one eligibility used for `j=1`. Recomputing
`splitPower`/`splitDot` from their definitions gives `splitDot f 1 a b = C·A_r` and
`(III) ⟺ A_r = Σ_q C_q ε_q`. The implications (1) ⇒ `P < P₀`, then (3) with `0 < λ = nΔ < 1`, then
the identity (4) and the weakening (5), are all correct; the minimum of (5) over `n ≥ 2` is
`log N - 2d_N + 6 - κ_N - |log ε|`, which tends to infinity uniformly in `n` and `r`. The side remark
that nonzero `A_r` forces `R=1` remains valid with `η` free, because
`h₁(u) = J₁(a+ue,b) = C(1+uδ)^(n-2)(A_r+uB)` is independent of `η` (the `z¹` coefficient picks up
only `β_p`), so MA3 Lemma 2 still gives `(1+u)^R ∣ h₁`. The `P=0` boundary remark is also correct.

MA14.5. The three-equation form of §1 is equivalent to (I)-(III): `(I)+(II) = A₀ - εᵀMη`,
`(III) = A_r - c·ε`, and `(I) = A₀ - d·η - m·ε + εᵀMη`, which becomes `2A₀ - d·η - m·ε` once the
bilinear identity is used. In §2 the vector `x` is the cross product `m_R × (c_R/λ)` on the three
chosen rows, so `m·x = c·x = 0` identically; `ε = sx + λz` and `η = sy` then give `c·ε = A_r`,
`m·ε = 2A₀`, `εᵀMη = λWy = A₀` (this step uses `s² = λ`), and `d·η = 0`. An exact rational check on
random data confirms all four identities and the original (I)-(III). The limiting/minor argument,
the reverse bound `|A₀| ≤ S_M·max_i|e_i|²` with `A₀ ~ λℓ`, and the house remark
`770^(1/4)/√24 = 1.0765 > 1` are correct.

Certificate. Rebuilding `M` from the MA3 §1 formula independently (`sympy` `mobius`/`isprime`, no
shared code) gives `Q = {3,7,11,13,17,23,29,31}`,
`P = {101,107,109,113,131,137,149,151,167,173,179,191}`, row sums `(-13,-4,-2,-1,-1,-1,-1,-1)`,
`S_M = 24`, `Σm_q = -24`, `Σm_q² = 194`, all nonzero entries negative, and
`(w₀)_107 = -4log101 + 2log109 + 2log137 + 2log151 + 2log179 - 4log167` exactly, with
`109·137·151·179 ≠ 101²·167²`; `ℓ = -42.196` and `Q_* = aᵀMb = -205.9066`. The displayed table is
reproduced: `max_i|e_i| = 0.345314594`, `P = 1.75671`, `A_r = -2.05979·10^(-6)` at `r = 10^4`;
`0.0194271291`, `4.63423`, `-2.05907·10^(-10)` at `r = 10^6`; `0.00199344414`, `6.91104`,
`-2.05907·10^(-14)` at `r = 10^8`, with the (I)-(III) residuals at the working precision floor.

Consistency with the theorem. The MA14.5 family satisfies every hypothesis of `norm_splitDot_step` at
the identity place (`0 ≤ P`, the size package by the choice of `P`, `hvan` from (I)-(III) at `n = 5`,
`θ' = 11/50`). There is no contradiction with the lemma: `C|A_r| ~ 4118·r^(-2)` decays much faster
than its output `exp(nE_loc) ~ r^(-nΔ/2)`, so the raw exponent can be negative while the bound stays
true and useless.

Minor qualifications. (1) MA14.4 §1 should list the size package (`‖e_i‖ ≤ e^(H-P)`, `0 ≤ P`) and
the eligibility `1 ≤ θn` among the hypotheses, and "the `R=1` line-vanishing conditions" should be
read as including `1 ≤ θ'n < 2`. (2) In MA14.5 §2, `x_R = m_R × (c_R/λ)` must be read as the cross
product of the two 3-vectors on the three chosen rows; with scalar multiplication the claim
`m·x = c·x = 0` is false. (3) The constructed entries are non-integral (divisions by `λ` and by the
minors, and `√λ`), so the example refutes only the direct non-assembler per-place reading:
`Atom`/`IsIntegral` fails and MA14.1 §5's unconditional `P ≤ H` is untouched, as the milestone
already says. (4) "Every row sum is nonzero" is with `Q` taken as the row support; the formula also
allows `q = 2, 5, 19`, which have no entries at `N = 200`.

The Möbius bug is real and reaches further than MA14.5 states. The repository's `incidence.py`
returns `μ(6) = -1` instead of `+1` (13 of the first 50 values are wrong), so the tables in MA14.1 §6
(`S_M = 28, 58, 159`; `|P| = 27, 64` at `N = 1000, 2000`) and MA14.3 §4
(`A_r = -437.40, -3288.53, -14756.80`; `A₀ = -42.14, -132.24, -421.48`) are the faulty values.
Corrected at `N = 200, 1000, 2000`: `S_M = 24, 32, 81`; `|P| = 12, 21, 52`;
`A_r(r=2) = -408.48, -1997.20, -8723.79`; `A₀ = -39.21, -80.20, -246.70`. Every row sum is still
nonzero and `q_max` is unchanged, so the conclusions of MA14.1 and MA14.3 are unaffected, but those
tables should be recomputed.

Verification performed: `verify_budget.py`; `budget.lean` re-run under Lean 4.36.0 (no `sorry`, axioms
`propext`, `Classical.choice`, `Quot.sound`); and the scripts listed below.

Scripts (persistent copies in this repository, directory `ma14l2c/`): `verify_budget.py` (MA14.4
identity (4) and weakening (5)), `independent_check.py` (MA14.4 readout identity, (III), the
`J₀`/`J₁`/`h₁` closed forms, and (4)-(5) on 2·10^5 random admissible samples), `incidence_correct.py`
(correct Möbius values and incidence matrix), `check_construction_correct.py` (MA14.5 construction at
100 digits), `independent_check_145.py` (independent rebuild of the `N = 200` matrix, exact `w₀`
certificate, 60-digit construction), `exact_145.py` (exact rational check of MA14.5 §§1-2),
`faulty_vs_correct.py` (effect of the `incidence.py` Möbius bug). The originals remain in
`/tmp/opencode/ma14l2c/`, which MA14.4 and MA14.5 cite.
-->

---

# MA15 — the character-model full perturbation-family vanishing: no bridge-carrying probe can use it

**Milestone type:** paper-level proof (probe rigidity and a model-independent domination
statement) with a kernel-checked core (the character-model no-go, checked against the real
library definitions under `openai/math`, Lean `v4.34.1`), an exact symbolic check recomputed from
the definitions of `splitPower`/`splitDot`, and a numerical evaluation on the actual character
data. No Type-II estimate is claimed. No production module, trusted import list, or platform
catalogue was changed.

This milestone answers the pending node `rank-one-hvan` (`MA2 §6 · ATG.block §2`): *"hvan must
hold on `(a−e, b+t·e)` for all `t`, not only at `(a,b)`. The pair-supported root probes fail; a
different probe remains open."*

## 1. Verdict

**The node is closed negatively in the character-atom model.** Three independent facts, in
increasing generality:

1. **Rigidity (§2).** In the character model `I = Chars ⊕ {u}`, `a(u)=1`, `b(u)=0`, a probe that
   carries the sign-normalized bridge *as an identity in the data* is forced to be the prescribed
   MA1 §5 / MA10 sign probe, up to one invisible term `w·x(u)^n`. **There is no "different probe"
   carrying that bridge.** This converts MA9's conditional statement ("if a probe with the
   prescribed two-equal-character support exists…") into an unconditional one.
2. **Branch analysis (§3, kernel-checked).** For that probe, the full perturbation-family
   vanishing at `θ'` forces exactly one of:
   * `e(u)=1` (padding branch): the family vanishes automatically to order `n−3`, but
     `‖e‖_∞ ≥ 1` forces `P ≤ H`, so `norm_splitDot_step`'s exponent stays positive;
   * `e(u)≠1`, `1 ≤ θ'·n` (order `R=1`): the readout is **exactly** the linear form
     `n(n−1)·Σ_χ χ(−1)·ε(χ)·conj P_χ` in the perturbation, so the hypothesis already implies the
     desired estimate through a plain triangle inequality, and `norm_splitDot_step` is strictly
     weaker than that inequality;
   * `e(u)≠1`, `2 ≤ θ'·n` (order `R≥2`): the readout **vanishes**.
3. **General domination (§5).** Model-independently, for *every* probe, *every* data satisfying
   the size package and *every* order `R ≥ 1`, the same `hvan` hypothesis gives an elementary
   bound that is smaller than `norm_splitDot_step`'s output by at least a factor
   `2·e^{4n}/(n·6^{n−1}) > 1`. The library theorem is never the sharp consequence of its own
   hypotheses; the sharp consequence is the Taylor expansion at the cheap atom.

Consequently the full perturbation-family vanishing at `θ'` cannot be the source of a gain in the
character model, and the pending "different probe" does not exist.

## 2. Rigidity of the bridge probe

Let `K` be an infinite field of characteristic `0`, `I = Chars ⊕ {u}`, `a(χ)=A(χ)`, `a(u)=1`,
`b(χ)=B(χ)`, `b(u)=0`, and let `f : (Fin n → I) → ℤ` be a probe whose bridge identity

```text
splitDot f 1 (charA A) (charB B)  =  n(n−1)·Σ_χ σ(χ)·A(χ)·B(χ)        (σ(χ) = χ(−1))
```

holds **for all** `A, B : Chars → K`. Then the form `F(x) = splitDot f 0 x 0 = Σ_i f(i)·∏_k x(i_k)`
satisfies

```text
F(x)  =  κ·x(u)^{n−2}·Σ_χ σ(χ)·x(χ)²  +  w·x(u)^n ,      κ = n(n−1)/2 ,   w = f(u,…,u) .
```

*Proof.* For a tuple `i` let `S(i) = {k : i(k) ≠ u}` and `m(i) = |S(i)|`. Because `u` is the only
non-character coordinate, `∏_k x(i_k) = x(u)^{n−m(i)}·∏_{k∈S(i)} x(i_k)`, so

```text
F(x) = Σ_{m=0}^{n} x(u)^{n−m}·G_m(x),    G_m(x) = Σ_{i : m(i)=m} f(i)·∏_{k∈S(i)} x(i_k),
```

where `G_m` is homogeneous of degree `m` in the character variables. Since `b(u)=0` and `a(u)=1`,
the padding factor is constant along `b`, and

```text
splitDot f 1 (charA A) (charB B)  =  Σ_m dG_m(A)(B) ,
```

where `dG_m(A)(B)` is the directional derivative, homogeneous of degree `m−1` in `A`. Replacing
`A` by `λA` and comparing coefficients of `λ^{m−1}` (legitimate over an infinite field of
characteristic `0`) gives `dG_m(A)(B) = 0` for `m ≠ 2`, `m ≥ 1`, and
`dG_2(A)(B) = n(n−1)·Σ_χ σ(χ)A(χ)B(χ)`. Euler's identity `dG_m(A)(A) = m·G_m(A)` then gives
`G_m = 0` for `m ≠ 2`, `m ≥ 1`, and `2·G_2(A) = n(n−1)·Σ_χ σ(χ)A(χ)²`. The `m = 0` part is the
single tuple `(u,…,u)`. ∎

**Scope of the hypothesis.** The bridge is required as an identity in the data, i.e. the probe is
*format-prescribed*: its support and coefficients do not depend on the numerical values of
`A`, `B`. This is the reading of MA1 §5 / MA10, and it is the only reading under which the bridge
is a structural encoding rather than a numerical coincidence at one `N`. A probe tuned to the
actual data is outside the rigidity; see §6.

The rigidity is paper-level. `ma15_character_check.py` verifies it by solving the linear system
"bridge polynomial of every probe basis element = target" over the symmetrized (permutation-class)
probe coefficients: for `n = 2, 3, 4` and two characters the kernel is **one-dimensional**, spanned
by the constant tuple, and the prescribed class vector solves the system.

## 3. The three branches (kernel-checked)

Write `c = a − e`, `L(z,s) = c(u) + s·e(u) = (1−δ) + sδ` and
`X_χ(z,s) = c(χ) + z·B(χ) + s·ε(χ)`. For the probe of §2,

```text
F(c + z·b + s·e)  =  L^{n−2} · Q(z,s) ,      Q(z,s) = κ·Σ_χ σ(χ)·X_χ² + w·L² ,
```

and the family polynomial is `F(c + z(b+t·e)) = L(z,zt)^{n−2}·Q(z,zt)`. Hence:

* **`δ ≠ 1`.** `L` is a unit in `K[[z,s]]`, so the vanishing order is the order of the
  **quadratic** `Q`. Order `≥ 3` forces `Q ≡ 0`, i.e. `F ≡ 0` on the whole plane `c + ⟨b,e⟩`, and
  then the readout `dF_a(b)` vanishes. Order `≥ 2` (`R = 1`) is equivalent to the three conditions

  ```text
  (i)    κ·Σ_χ σ(χ)·(A(χ)−ε(χ))² + w·(1−δ)²  = 0
  (ii)   Σ_χ σ(χ)·(A(χ)−ε(χ))·B(χ)             = 0
  (iii)  2κ·Σ_χ σ(χ)·(A(χ)−ε(χ))·ε(χ) + 2w(1−δ)δ = 0
  ```

  The third condition is displayed in its `(i)`-reduced form; the raw `t`-coefficient of `J₁` is
  `2κ(1−δ)Σ_χ σ(χ)(A(χ)−ε(χ))ε(χ) + (n−2)δκΣ_χ σ(χ)(A(χ)−ε(χ))² + wn(1−δ)²δ = 0`, which is
  equivalent to (iii) once (i) is used. Condition (ii) alone gives the **readout identity**

  ```text
  Σ_χ χ(−1)·D_χ·conj(P_χ)  =  Σ_χ χ(−1)·ε(χ)·conj(P_χ) ,
  ```

  i.e. `S_N` is a linear form in the perturbation. The triangle inequality then gives
  `|S_N| ≤ ‖ε‖_∞·Σ_χ|P_χ|`, which is exactly the estimate the framework is supposed to produce —
  and `norm_splitDot_step`'s bound is strictly larger (it carries the format cost `n·(D+F+4)`).

* **`δ = 1`.** `L = s`, so the family polynomial is divisible by `z^{n−2}`: the family vanishes
  automatically for every `θ'` with `θ'·n < n−2`. But `e(u)=1` forces `‖e‖_∞ ≥ 1`, so the size
  package `‖e_i‖ ≤ e^{H−P}` gives `P ≤ H` and the exponent
  `D+F+4+H−(θ'−θ)P ≥ D+F+4+(1−(θ'−θ))H > 0` is positive: the framework's estimate is vacuous.

The declarations `character_hvan_readout`, `character_hvan_readout_zero`,
`character_padding_vanishing`, `character_padding_proximity` and the packaged
`MA15_character_hvan` in `ma15_character_hvan.lean` prove exactly these statements for the
library's own `splitDot` / `PairVanishes`, for every commutative ring (respectively every field of
characteristic `0`), every `A, B, ε, δ, w`, every `t`, and every `θ'`. They use no arithmetic
property of the characters.

## 4. Display on the actual data (not an input to the verdict)

**No numerical input enters the verdict.** The rigidity of §2 is an algebraic identity, the three
branches of §3 are kernel-checked for *all* `A, B, ε, δ, w, t, θ'`, and the domination of §5 is an
inequality in `D, F, H, P, R, n`. The script `ma15_character_numeric.py` exists only as a display,
for two purposes.

* **It shows the obstruction is not an artefact of a degenerate parameter choice.** On the actual
  character data (`N = 200` and `N = 1000`), the readout identity of §3 forces

  ```text
  ‖ε‖_∞  ≥  |S_N| / Σ_χ |P_χ|   =  12.48  (N=200) ,  10.82  (N=1000) ,
  ```

  so the perturbation cannot be small and `P ≤ H − log‖ε‖_∞` stays at `2.17` and `3.82`, while
  `norm_splitDot_step` would need `P ≥ 18 … 135` for `n ∈ {2,3,5}` and `Δ ∈ {0.1, 0.5}`. The gap
  grows with `N`.
* **It validates the `D_χ`, `P_χ` implementation** through the bridge
  `|S_N| = φ(N)·|T^×(N)|` (relative error `4·10^{−16}` at `N = 200`, `4·10^{−15}` at `N = 1000`).

The same script records `|Σ_χ χ(−1)·conj(P_χ)²| ≠ 0` (`16108` at `N = 200`, `143921` at
`N = 1000`), which shows that for the actual data the `R ≥ 2` branch is impossible outright. This
is **not** used: §3 proves the stronger, unconditional statement that `R ≥ 2` forces the readout to
vanish, and the no-go needs no information about that sum.

Nothing in this section is a proof obligation of the node; deleting the script would not change
the verdict.

## 5. Why `norm_splitDot_step` is never sharp (model-independent)

Let `f` be **any** probe, `a, b, e` any data with `‖a‖, ‖b‖ ≤ e^H`, `‖e‖ ≤ e^{H−P}`, `P ≥ 0`, and
suppose the family vanishes at order `R ≥ 1`, i.e. `∀ t, PairVanishes f θ' (a−e) (b+t·e)` with
`θ'·n ≥ R`. Writing `Φ(z,s) = F(a−e+zb+se) = Σ γ_{jm} z^j s^m`, the family condition is
`γ_{jm} = 0` for `j+m ≤ R` (the "plane lemma": vanishing along every line through the point
`a−e` in the plane spanned by `b` and `e` is equivalent to vanishing of all terms of total degree
`≤ R` of the bivariate form). Hence

```text
splitDot f 1 a b  =  Σ_{m ≥ R} γ_{1m} ,
γ_{1m} = Σ_i f(i)·Σ_{k} Σ_{T ⊆ [n]\{k}, |T|=m} b(i_k)·∏_{k'∈T} e(i_{k'})·∏_{k''∉T∪{k}} (a−e)(i_{k''}) ,
```

and therefore, with `card I ≤ e^D` and `|f(i)| ≤ e^{F n}`,

```text
|splitDot f 1 a b|  ≤  e^{n(D+F+H)} · n · 6^{n−1}/2 · e^{−RP} .
```

`norm_splitDot_step` at an Archimedean place (`c = 1`) gives `e^{n(D+F+4+H) − (θ'−θ)nP}`, and
`(θ'−θ)n ≤ R` because `θ n ≥ 1` and `R = ⌊θ'n⌋ ≥ θ'n − 1`. The ratio of the two bounds is at least

```text
2·e^{4n} / (n·6^{n−1}) · e^{(R−(θ'−θ)n)P}  ≥  2·e^{4n}/(n·6^{n−1})  >  1 .
```

At an ultrametric place (`c = 0`) the framework's bound is `e^{nH − (θ'−θ)nP}` and the direct
estimate is `e^{nH}·e^{−RP}` up to the same combinatorial constant, so the domination is even more
favourable there.

So the library theorem is **never** the sharp consequence of its own hypotheses: the sharp
consequence is the elementary expansion at the cheap atom, and it is better by at least
`e^{2.2n}/n`. In particular the `R = 1` case of this estimate is exactly the "readout is a linear
form in the perturbation" phenomenon of MA9 §4 (character model) and of MA14.4's condition (III)
(root model); the general statement explains both at once.

`ma15_domination_check.py` checks the plane lemma in both polarities, the identity
`splitDot f 1 a b = Σ_{m≥R} γ_{1m}` in exact rational arithmetic, the validity of the direct
bound, and the ratio on an explicit instance (at `n = 4` the measured ratio is `20569.7`, exactly
the predicted floor `2e^{4n}/(n·6^{n−1})`).

## 6. Scope

* **What is closed.** The node `rank-one-hvan` in the character-atom model: no format-prescribed
  bridge-carrying probe can satisfy the full perturbation-family vanishing at `θ'` in a way that
  makes `norm_splitDot_step` produce a gain.
* **What is not claimed.** (a) The rigidity of §2 is paper-level, with the symbolic kernel
  computation of §2 as its check; the branch analysis of §3 is kernel-checked. (b) The
  prime-power variant of MA2 §3 (`A_χ(r)`, `B_χ(s)` with the logarithmic weights outside the atom)
  needs the polarization of the sibling node `signed-bridge` before the same question can be
  posed; this milestone does not address it. (c) Formats with **two or more** padding coordinates
  admit bridge-neutral corrections (e.g. `(x_{u₁}−x_{u₂})·G`), which are invisible at the atom but
  active on the family; their use costs coefficient height proportional to the inverse
  perturbation size and is outside the rigidity. The character model of MA1 §5 / MA8 / MA9 / MA10
  has exactly one padding coordinate. (d) A probe tuned to the numerical data is outside the
  rigidity; by §5 such a probe is subject to the same domination, so it cannot improve the
  framework's bound either. (e) `TP`-cheapness, probe compatibility, the uniform thresholds, and
  every other node are untouched.
* **Relation to MA9.** MA9 proved the order cap for the prescribed support *conditionally*. §2
  removes the condition for format-prescribed bridge-carrying probes, and §3 re-derives MA9's
  Branch A / Branch B as the `δ ≠ 1` and `δ = 1` cases of one computation, now kernel-checked.
* **Relation to MA14.4/MA14.5.** The readout identity of §3 is the character-model instance of
  MA14.4's condition (III); §5 shows that the mechanism is model-independent.

## 7. Verification and files

* `ma15_character_hvan.lean` — kernel-checked against the real library definitions
  (`OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerLocal`), Lean `v4.34.1`, no `sorry`,
  axioms `[propext, Classical.choice, Quot.sound]`:

  ```text
  cd ~/github.com/openai/math/lean
  lake env lean ~/github.com/fuck-tencent/goldbach-atg/ma15_character_hvan.lean     # EXIT=0
  ```

  Like `ma11b3b_rank_cut.lean` and `ma14_l4.lean`, the file must **not** be added to the port's
  `lakefile.toml` roots.
* `ma15_character_check.py` — exact symbolic check recomputing `splitPower`/`splitDot` from their
  definitions over all tuples: the bridge, the family closed form, the three `R = 1` conditions
  and the readout identity, the `R ≥ 2` statement, the padding branch, the rigidity kernel, and
  the plane lemma in both polarities.
* `ma15_character_numeric.py` — display only (§4): the actual character data `D_χ`, `P_χ`,
  `S_N`, `Q` at `N = 200, 1000`, the forced perturbation size, and the resulting proximity gap.
  No numerical input is used by the verdict of §1–§3 or §5.
* `ma15_domination_check.py` — the model-independent statement of §5: plane lemma, the identity
  `splitDot f 1 a b = Σ_{m≥R} γ_{1m}`, the direct bound, and the framework/direct ratio.

All four files live in this repository next to the other `ma*.lean` / `ma*_check.py` milestone
files.

## 8. Resulting status

```text
Character-atom model (MA2)
├── rank-one-hvan   Full rank-one perturbation-family vanishing at θ'   closed (analytic no-go)
│                   rigidity of the bridge probe (paper + symbolic) and the three-branch
│                   no-go (kernel-checked against the library)
├── tp-cheapness    All-conjugates TP-cheapness at w−g and w+d           unstarted, unchanged
├── signed-bridge   Shared-character polarization / signed bridge        pending, unchanged
└── probe-compatibility  Compatibility with the assembler's probe        pending, unchanged
```

`ATG.json` is synchronized with this verdict: `rank-one-hvan` is `dead`, with the scope
qualifiers of §6 recorded in its summary, `evidence` and tags; no other node changed. Following the
tree's convention for resolved nodes, its `milestone` field now reads
`MA2 §6 · ATG.block §2 · MA15`: the obligation was registered under `MA2 §6 · ATG.block §2`, and
MA15 is the milestone that answers it. `ATG.html` is not regenerated by this milestone.

---

# MA16 — the assembler's actual probe and the bridge: the node is a proximity statement, and it is refuted

**Milestone type:** a general estimate for the assembler's own cheap-locus vanishing and an exact
arithmetic certificate at `N = 20`, both kernel-checked against the real library definitions
(Lean 4.36.0, 0 `sorry`, axioms `[propext, Classical.choice, Quot.sound]`), plus a symbolic
recomputation from the definitions of `splitPower`/`splitDot` and a numerical evaluation on the
actual character data. No Type-II estimate is claimed. No production module, trusted import list,
or platform catalogue was changed.

This milestone answers the pending node `probe-compatibility` (`MA2 §5 · MA8.1`): *"prove that the
assembler's actual probe is compatible with the sign-normalized character bridge"*.

## 1. Verdict

**The node is closed negatively, and it is not an independent obligation.**

1. **The statement is not well-posed as literally written.** `Multiplicity.assemblyStep` is an
   existence statement (`∀ᶠ n, ∃ f`); "the assembler's actual probe" is not a canonical object.
   The only well-posed reading is: *does there exist a functional `f` satisfying the assembler's
   specification — `|f i| ≤ 2^{10^6·B·(h/g)·n}`, `splitDot f 0 Y Y ≠ 0`, and
   `PairVanishes f θ a' b'` for every atom pair `(a', b')` of prices `≤ w − g`, `≤ w + d` — which
   also carries the bridge `splitDot f 1 a b = c·n(n−1)·φ(N)·T^×(N)` with `c ≠ 0`?*

2. **In that reading the node is a proximity statement, not a probe statement (Theorem MA16-A).**
   For *any* functional `f` — no hypothesis on its form, no rigidity, no format-prescription — the
   assembler's own cheap-locus vanishing at the cheap pair `(a − e, b)` bounds the readout at the
   true legs by the size of the perturbation alone:

   ```text
   splitDot f 1 (a − e) b = 0   ⟹
   |splitDot f 1 a b| ≤ n(n−1)·2^{n−2}·e^{n(D+F+H)−P},
   ```

   and with the bridge

   ```text
   |T^×(N)| ≤ 2^{n−2}·e^{n(D+F+H)−P}/φ(N).
   ```

   So compatibility plus proximity *gives* the Type-II estimate, by a two-line expansion at the
   cheap atom: the framework's `norm_splitDot_step` is not needed, and applied to the assembler's
   actual output it has `θ' = θ`, hence gain `0`. The whole content of "compatibility" is the
   existence of a cheap atom within `e^{H−P}` of the bridge leg with `P ≳ n(D+F+H) + log(1/(εφN))`
   — the `tp-cheapness`/proximity obligation, not a probe obligation.

3. **With the framework's gain budget the package is empty (Theorem MA16-B, kernel-checked).**
   The budget `P ≥ n(D+F+4+H)` — the `PairVanishes.far` gain `D+F+4+H < θ·P` at the rate
   `θ = 1/n`, which the assembler's rate condition `2dθ + 400√θ ≤ g/2` allows for large `n` —
   turns the bound of (2) into `|T^×(N)| ≤ e^{−8}/φ(N)` for every `n ≥ 2`. At `N = 20`,
   `T^×(20) = −log 3·log 11 < −2` (kernel-checked), so **no functional is at once the assembler's
   probe and bridge-carrying**. The same failure holds at every tested `N`, with a margin growing
   from `6.3·10⁴` at `N = 20` to `2.7·10¹²` at `N = 50000`.

4. **The obstruction is independent of the form of the probe.** Theorem MA16-A uses only the
   vanishing at the cheap pair and the bridge; MA15's rigidity is not needed. A probe produced by
   a *specialized* assembly theorem is subject to the same obstruction as long as it annihilates
   the cheap pair — which is the assembler's mechanism.

5. **Same-legs reading (Theorem MA16-C, kernel-checked).** If the bridge's own legs are the cheap
   pair, the assembler's vanishing gives `splitDot f 1 a b = 0`, so the bridge forces
   `T^×(N) = 0`; at `N = 20` this is refuted.

6. **Format-prescribed reading (Theorem MA16-D, kernel-checked).** With MA15's rigidity, the
   assembler's own vanishing at the *single* cheap pair — no perturbation family — already forces
   the readout identity `S_N = Σ_χ χ(−1)·ε(χ)·conj(P_χ)`: MA15's `character_hvan_readout` with the
   family replaced by its `t = 0` instance.

## 2. The setting, read off the library

```text
Multiplicity.lift (Dual/Spec.lean:56)          ∀ᶠ n, ∃ f : (Fin n → I) → ℤ,
    |f i| ≤ 2^(10^6·B·(h/g)·n),
    splitDot f 0 Y Y ≠ 0,
    ∀ a' b', Atom … (w−g) a' → Atom … (w+d) b' → PairVanishes f θ a' b'

norm_splitDot_step (Dual/SplitPowerLocal.lean:98)
    card I ≤ e^D,  |f i| ≤ e^{F·n},  ‖a i‖ ≤ e^H,  ‖b i‖ ≤ e^H,  0 ≤ P,  ‖e i‖ ≤ e^{H−P},
    hvan : 0 < P → ∀ t, PairVanishes f θ' (a − e) (b + t·e),
    ‖splitDot f j a b‖ ≤ exp((c·(D+F+4) + H − (θ'−θ)·P)·n)

bridge (MA10, kernel-checked)
    splitDot f₀ 1 a b = n(n−1)·Σ_χ χ(−1)·D_χ·conj(P_χ) = n(n−1)·φ(N)·T^×(N)
```

The framework's own hypotheses put the cheap atom at `a − e`, the cheap direction at `b + t·e`,
and the readout at `a`. Instantiating the assembler's conclusion at the cheap pair `(a − e, b)`
gives, for `1 ≤ θ·n` (the degree-one eligibility of MA5 §2 / MA15 §5),

```text
splitDot f 1 (a − e) b = 0.
```

This is the only property of the assembler's probe used below; no symmetry, integrality, house or
`TP` hypothesis enters the estimate, and no hypothesis on the form of `f` is made.

## 3. Theorem MA16-A — the sharp consequence of the assembler's own output

**Theorem MA16-A [K].** Let `I` be finite, `f : (Fin n → I) → ℤ` any functional, `a, b, e : I → ℂ`,
and let `D, F, H, P` satisfy the size package of `norm_splitDot_step`
(`card I ≤ e^D`, `|f i| ≤ e^{F·n}`, `‖a i‖ ≤ e^H`, `‖b i‖ ≤ e^H`, `‖e i‖ ≤ e^{H−P}`, `0 ≤ P`). Then
for every `n ≥ 2`

```text
‖splitDot f 1 a b − splitDot f 1 (a − e) b‖ ≤ n(n−1)·2^{n−2}·e^{n(D+F+H)−P}.
```

If in addition `splitDot f 1 (a − e) b = 0` and
`splitDot f 1 a b = c·n(n−1)·φ(N)·T^×(N)` with `c ≠ 0`, then

```text
|T^×(N)| ≤ 2^{n−2}·e^{n(D+F+H)−P}/φ(N).
```

*Proof.* `splitPower n 1 a b i = Σ_k b(i_k)·∏_{k'≠k} a(i_{k'})`, so the difference of the two
readouts is `Σ_i f(i)·Σ_k b(i_k)·(∏_{k'≠k} a(i_{k'}) − ∏_{k'≠k}(a−e)(i_{k'}))`. The telescoping
bound `|∏_{j∈s} x_j − ∏_{j∈s} y_j| ≤ Σ_{j∈s}|x_j − y_j|·M^{|s|−1}` with `M = 2e^H` gives
`(n−1)·e^{H−P}·(2e^H)^{n−2}` for the inner difference, and the sum over the `card I^n` words with
`|f i| ≤ e^{F·n}` gives the stated bound. ∎

**Reading.** The bound is the Taylor expansion of the readout at the cheap atom, with the *full*
proximity exponent `P` as the gain. Three consequences:

* `norm_splitDot_step` is not needed. Applied to the assembler's actual output it has `θ' = θ`
  (the assembler supplies no perturbation family), so its gain `(θ'−θ)·P` is `0` and its bound
  `e^{n(D+F+4+H)}` is dominated by MA16-A once `P ≥ 4n + log(n(n−1)·2^{n−2})`. This is MA15 §5's domination
  statement for the case the assembler actually supplies (`R = 1`, `t = 0`), with the sharper
  constant `2^{n−2}` in place of `6^{n−1}/2`.
* Compatibility plus proximity gives the estimate directly:
  `|T^×(N)| ≤ ε·N` follows from

  ```text
  P ≥ n(D+F+H) + (n−2)·log 2 + log(1/(ε·φ(N)·N)).
  ```

  So the node is not an obstacle to be removed; it reduces to the proximity obligation.
* The proximity it demands is very strong. With the assembler's own probe height
  `F = 10^6·B·(h/g)·log 2` and `D ≥ log(φ(N)+1)`, the cheap atom must agree with the bridge leg to
  within `e^{−(n−1)H−n(D+F)}` in every coordinate, and the assembler's own `F` makes this far
  smaller still.

Required proximity at `F = 0` (the assembler's actual `F` only increases it), from
`ma16_probe_check.py`:

| `N` | `n = 2`, `ε = 0.1` | `n = 3`, `ε = 0.1` | `n = 5`, `ε = 0.1` |
|---|---|---|---|
| 20 | `P ≥ 6.37`, `‖e‖ ≤ 1.8·10⁻²` | `P ≥ 11.63`, `‖e‖ ≤ 9.5·10⁻⁵` | `P ≥ 22.16`, `‖e‖ ≤ 2.5·10⁻⁹` |
| 100 | `P ≥ 9.00`, `‖e‖ ≤ 5.4·10⁻³` | `P ≥ 17.19`, `‖e‖ ≤ 1.5·10⁻⁶` | `P ≥ 33.56`, `‖e‖ ≤ 1.2·10⁻¹³` |
| 200 | `P ≥ 10.81`, `‖e‖ ≤ 2.2·10⁻³` | `P ≥ 20.60`, `‖e‖ ≤ 1.2·10⁻⁷` | `P ≥ 40.17`, `‖e‖ ≤ 3.9·10⁻¹⁶` |
| 1000 | `P ≥ 13.79`, `‖e‖ ≤ 5.0·10⁻⁴` | `P ≥ 26.68`, `‖e‖ ≤ 1.3·10⁻⁹` | `P ≥ 52.45`, `‖e‖ ≤ 8.2·10⁻²¹` |

## 4. Theorem MA16-B — the package is empty at `N = 20`

**Theorem MA16-B [K].** Let `I` be finite, `n ≥ 2`, `f : (Fin n → I) → ℤ`, `a, b, e : I → ℂ`, and
let `D, F, H, P, θ` satisfy the size package of `norm_splitDot_step` together with the gain budget
`n(D+F+4+H) ≤ P`. Then the following are incompatible:

```text
(i)   PairVanishes f θ (a − e) b   with   1 ≤ θ·n        (the assembler's own output)
(ii)  splitDot f 1 a b = c·n(n−1)·φ(20)·T^×(20),  c ≠ 0   (the bridge)
```

*Proof.* `unitTypeII_vanishing_bound_gain` gives `|T^×(20)| ≤ e^{−8}/φ(20) = e^{−8}/8`, while
`unitTypeII_20_lt` gives `T^×(20) < −2`. ∎

The arithmetic certificate is exact and small: at the cutoff `U = ⌊20^{1/5}⌋ = 1` the Type-II
pairs are `(2,2), (2,3), (2,4), (3,2), (3,3), (4,2)`; the reflected values
`N − mn = 16, 14, 12, 14, 12` are not coprime to `20`, so only `(3,3)` contributes and

```text
T^×(20) = a₃·Λ(3)·Λ(11) = −log 3·log 11 < −2.
```

The same failure at every tested `N` (`ma16_probe_check.py`, values of `T^×` as in MA10 §5):

| `N` | `φ(N)` | `T^×(N)` | `φ(N)·\|T^×\|` | `e^{−8}/φ(N)` | violation factor |
|---|---|---|---|---|---|
| 20 | 8 | `−2.634357` | `21.07` | `4.19·10⁻⁵` | `6.3·10⁴` |
| 100 | 40 | `−52.492164` | `2099.7` | `8.39·10⁻⁶` | `6.3·10⁶` |
| 200 | 80 | `−205.906621` | `16472.5` | `4.19·10⁻⁶` | `4.9·10⁷` |
| 1000 | 400 | `−474.264019` | `189705.6` | `8.39·10⁻⁷` | `5.7·10⁸` |
| 2000 | 800 | `−1435.790518` | `1148632.4` | `4.19·10⁻⁷` | `3.4·10⁹` |
| 8000 | 3200 | `−8195.431810` | `26225381.8` | `1.05·10⁻⁷` | `7.8·10¹⁰` |
| 20000 | 8000 | `−13618.905570` | `108951244.6` | `4.19·10⁻⁸` | `3.2·10¹¹` |
| 50000 | 20000 | `−45038.878779` | `900777575.6` | `1.68·10⁻⁸` | `2.7·10¹²` |

## 5. Theorems MA16-C and MA16-D — the same-legs and format-prescribed readings

**Theorem MA16-C [K] (same legs).** If the bridge's own legs are the cheap pair, i.e.
`PairVanishes f θ a b` with `1 ≤ θ·n`, then `splitDot f 1 a b = 0`. With the bridge at `N = 20`
this forces `T^×(20) = 0`, contradicting `T^×(20) < −2`. More generally the same-legs reading is
refuted for every `N` with `T^×(N) ≠ 0`.

**Theorem MA16-D [K] (format-prescribed).** In the character model
`I = Chars ⊕ {u}`, `a(χ) = A(χ)`, `a(u) = 1`, `b(χ) = B(χ)`, `b(u) = 0`, `e(χ) = ε(χ)`,
`e(u) = δ`, and for the sign probe `f₀` of MA1 §5 / MA10 with the invisible `w`-term of MA15 §2:
if `PairVanishes f₀ θ (a − e) b` with `1 ≤ θ·n` and `δ ≠ 1`, then

```text
splitDot f₀ 1 a b = n(n−1)·Σ_χ σ(χ)·ε(χ)·B(χ).
```

Thus the assembler's own vanishing at the single cheap pair already forces the readout identity
of MA9 §4 / MA15 §3; the perturbation family of `rank-one-hvan` is not needed. In the character
instantiation this reads `S_N = Σ_χ χ(−1)·ε(χ)·conj(P_χ)`, hence
`‖ε‖_∞ ≥ |S_N|/Σ_χ|P_χ| ≥ |T^×(N)|/max_χ|P_χ|` — the forced perturbation of MA15 §4, which at
`N = 200, 1000` is `12.48` and `10.82`.

## 6. Scope

* **What is closed.** The node `probe-compatibility` in the only reading in which the framework
  produces an estimate: for every `n ≥ 2`, no functional can simultaneously annihilate the cheap
  pair `(a − e, b)` (the assembler's own output) and carry the bridge, in a package with the size
  hypotheses of `norm_splitDot_step` and the gain budget `P ≥ n(D+F+4+H)`. Outside that reading —
  the cheap atom farther than `e^{H−P}` from the bridge leg — the framework's own estimate has no
  gain, so the node has no content there.
* **The node is not an independent obligation.** In the data-tuned reading (no format-prescription)
  the node reduces to the proximity obligation: compatibility plus
  `P ≥ n(D+F+H) + log(1/(εφN))` gives `|T^×(N)| ≤ εN` by Theorem MA16-A, with no use of the
  framework's `hvan` family. What remains open is `tp-cheapness` (does a cheap atom exist at all,
  and how close to the bridge leg?), not the probe.
* **Form-independence.** Theorems MA16-A and MA16-B make no assumption on the form of `f`. They
  therefore also apply to a probe produced by a specialized assembly theorem, as long as that
  probe annihilates the cheap pair. The `specialized-assembly` path is not closed by this
  milestone as a construction problem, but any probe it produces is subject to the same
  obstruction.
* **Contradiction-argument caveat (MA8 §4).** In a proof by contradiction the incompatibility of a
  package would be the desired success step only if the package were derived from the negation of
  the estimate. It is not: the bridge is an unproved encoding claim about the probe, independent of
  the size of `T^×`. What is refuted is the encoding claim itself.
* **Fixed-`N` versus asymptotic.** The kernel-checked refutation is at `N = 20`. The framework's
  target has the quantifier order `∀ε ∃N₀ ∀N ≥ N₀`, and a single `N` does not refute that form;
  but the package is required at every `N` in range, and the same failure holds at every tested `N`
  with a margin growing with `N`. No lower bound on `|T^×(N)|` for all large `N` is claimed.
* **What is not claimed.** No statement about `tp-cheapness`, the uniform thresholds, the
  integrality question of MA8 §5, the principal-character main term, or the root-degree branch.
  The `Probe` structure's nonvanishing `splitDot f 0 Y Y ≠ 0` is not used, and the target `Y` plays
  no role. `norm_splitDot_step` itself is not re-derived.
* **Relation to MA15.** MA16-A is MA15 §5's direct expansion with `R = 1` and `t = 0`, i.e. for
  what the assembler actually supplies, with the sharper constant `2^{n−2}`; MA16-D is MA15's
  `character_hvan_readout` with the family replaced by its `t = 0` instance. MA15's rigidity is
  not needed for MA16-A, MA16-B or MA16-C.

## 7. Verification and files

* `ma16_probe_compatibility.lean` — kernel-checked against the real library definitions
  (`OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPower` / `SplitPowerLocal`), the port's
  `ma10_bridge.lean` (`unitTypeII`, `cutU`) and `ma15_character_hvan.lean` (the character model),
  Lean `v4.36.0` with the pinned Mathlib, no `sorry`, axioms
  `[propext, Classical.choice, Quot.sound]` for all exported statements:

  ```text
  cd ~/github.com/fuck-tencent/goldbach-atg
  lake env lean -R . -o /tmp/opencode/ma16/ma15_character_hvan.olean ma15_character_hvan.lean
  LEAN_PATH=/tmp/opencode/ma16:$LEAN_PATH lake env lean ma16_probe_compatibility.lean     # EXIT=0
  ```

  | declaration | content |
  |---|---|
  | `norm_prod_sub_prod_le` | telescoping bound for a difference of products |
  | `splitPower_one_eq_sum` | `splitPower n 1 a b i = Σ_k b(i_k)·∏_{k'≠k} a(i_{k'})` |
  | `norm_splitPower_one_sub_le` | the degree-one split power at `a` minus the one at `a − e` |
  | `splitDot_one_sub_le` | **Theorem MA16-A** |
  | `unitTypeII_vanishing_bound` | MA16-A with the bridge: `\|T^×\| ≤ 2^{n−2}·e^{n(D+F+H)−P}/φ(N)` |
  | `unitTypeII_vanishing_bound_gain` | the same with `P ≥ n(D+F+4+H)`: `\|T^×\| ≤ e^{−8}/φ(N)` |
  | `unitTypeII_20`, `unitTypeII_20_lt` | `T^×(20) = −log 3·log 11 < −2` |
  | `ma16_no_go_20` | **Theorem MA16-B** |
  | `ma16_no_go_20_same_legs` | **Theorem MA16-C** |
  | `character_vanishing_readout` | **Theorem MA16-D** |
  | `character_vanishing_same_legs` | the same-legs statement in the character model |

* `ma16_probe_check.py` — exact symbolic checks recomputing `splitPower`/`splitDot` from their
  definitions over all tuples (the expansion identity, the telescoping bound, the estimate on
  size-package instances, the format-prescribed readout identity, the same-legs statement), and
  the arithmetic part: `T^×(N)` with a correct Möbius sieve at `N = 20, 100, 200, 1000, 2000,
  8000, 20000, 50000` (matching MA10 §5), the violation factors, and the required proximity.
  The `D_χ`, `P_χ` evaluation reproduces MA15 §4's `12.48` (`N = 200`) and `10.82` (`N = 1000`).

Both files live in this repository next to the other `ma*.lean` / `ma*_check.py` milestone files.
Like `ma11b3b_rank_cut.lean`, `ma14_l4.lean` and `ma15_character_hvan.lean`, the Lean file must
**not** be added to the port's `lakefile.toml` roots.

## 8. Resulting status

```text
Character-atom model (MA2)
├── rank-one-hvan         Full perturbation-family vanishing at θ'        closed (MA15)
├── tp-cheapness          All-conjugates TP-cheapness at w−g and w+d      unstarted, unchanged
├── signed-bridge         Shared-character polarization / signed bridge   dead, unchanged
└── probe-compatibility   Compatibility with the assembler's probe        closed (analytic no-go)
                          the node is the proximity obligation; with the framework's gain budget
                          the package is empty at N = 20 (kernel-checked) and at every tested N
```

`ATG.json` is synchronized with this verdict: `probe-compatibility` is `dead`, with the scope
qualifiers of §6 recorded in its summary, `evidence` and tags; no other node changed. Following
the tree's convention for resolved nodes, its `milestone` field now reads `MA2 §5 · MA8.1 · MA16`:
the obligation was registered under `MA2 §5 · MA8.1`, and MA16 is the milestone that answers it.
`ATG.html` is not regenerated by this milestone.

---

# MA17 — all-conjugates `TP`-cheapness at `w−g` and `w+d`: padded injective lifts exist, the price is conjugation-invariant, and the cheap locus they create rules out a bridge-supported probe

**Milestone type:** paper-level answer to an external review question (`ATG.questions.md`, answered
by `ATG-solutions.md` / `ATG-solutions.pdf`), with an independent re-derivation of the
load-bearing steps and two small kernel-checked inputs run outside this repository. No new Lean
declaration in the port, and no Type-II estimate is claimed. No production module, trusted import
list, or platform catalogue was changed.

This milestone answers the **price question** of the pending node `tp-cheapness` (`MA2 §4`):
*"all-conjugates `TP`-cheapness at `w−g` for the base atom and at `w+d` for the direction, for the
integral prime-power character atom (and for the root-degree atom)"*. MA2.1 closed the house half
of MA2 §4; the price half was recorded as `unstarted` through MA2.2, MA15 and MA16. It does not
close the node as an obligation on the route to the Type-II estimate (§1.6, §9).

## 1. Verdict

1. **The price conditions are satisfiable, non-vacuously (§3).** On a padded single wire with an
   *injective* lift, the root-degree atom and the prime-power atom are cheap at `w−g` in every
   conjugate, and both directions are cheap at `w`, hence at `w+d`. Explicit parameters, exact
   ranks and exact prices are given.
2. **The all-conjugates half was never an extra obligation (§4).** `TP` is invariant under every
   field automorphism of `ℂ`, so one embedding suffices for the price. Purity, every flattening
   rank, tensor rank, zeros and the number of distinct coordinate values are invariant by the same
   argument; only absolute values — the house bound — need a separate check.
3. **The cheapness so obtained cannot carry the bridge (§5).** In the intended regime the
   assembler's `Probe` interface annihilates the split powers of order `0`, `1` and `2` of every
   cheap pair, in particular of the pair `(a, Y)` with `Y` the target direction. With a cheap base
   whose filler coordinate is nonzero, order `2` forces `R(Y) = 0`, hence `splitDot f 0 Y Y = 0`,
   contradicting the assembler's nonvanishing. This obstruction needs no proximity or budget
   hypothesis and is independent of MA16's proximity obstruction.
4. **Corrections to the question (§7).** Faithfulness must be injectivity with nonzero signs; the
   character field is `ℚ(ζ_e)` with `e` the exponent of `(ℤ/N)^×`, not `ℚ(ζ_N)`; and the
   "shorter multiset" constraint of the question's §5.8 needs the slack `k+1 ≤ m/2`.
5. **What is not settled (§6).** The proximity obligation at the *actual* Goldbach point. The
   product-formula bound and a singular-value bound at a fixed point are recorded; moving examples
   show that thinness of the cheap locus alone gives no uniform separation.
6. **This does not close the Type-II estimate.** A proof of `TP`-cheapness is one input of the
   framework, not a route to `rawTypeII N = o(N)`. The assembler's conclusion still needs a cheap
   atom within `e^{H−P}` of the bridge leg together with the gain budget — the package MA16
   refutes at `N = 20` — and the bridge itself is unavailable: the root-degree bridge is ruled out
   in the intended regime by §5, and the prime-power polarization node `signed-bridge` is dead
   (MA16 §8). The node is therefore answered at the price level only, and stays open as an
   obligation toward Type-II.

## 2. Faithfulness and the price facts (Q1, Q2)

**Faithfulness (Q1).** The literal base condition is vacuous: with the row constantly `i₀`, signs
equal to the diagonal indicator and `Y ≡ 1`, the lift is `T(i₀)·I_m`, the lifted target is the
identity, every input costs at most `w`, and any integral atom of admissible house with
`a(i₀) = 0` costs `−∞` in every embedding. The correct non-degeneracy condition is **injectivity
with nonzero signs**: for each raw letter `i` there must be a position `x` with `row(x) = i` and
`|sign(x)| = 1`. Surjectivity of `row` alone overlooks zero signs, which erase the corresponding
basis vector. For a Laurent lift the same criterion is required at each nonzero parameter, and on
degree-zero positions to recover letters from the leading lift alone.

**Prices (Q2).** Write `π_L(T) = inf{p : TP(L,T,p)}`. For a region `R` let `r_R(T)` be the matrix
rank after grouping the data in `R` against the rest, and for a split `S | Sᶜ` of the output sites
let `δ_S` be the smallest distance between the two sides.

* **Cut bound.** A tensor supplied by a network factors through the labels of the wires crossing
  any region, and the distance function is 1-Lipschitz, so integrating over the neighbourhoods of
  `S` gives

  ```latex
  \pi_L(T)\ \ge\ \max_S\ \delta_S\,\log_2 r_S(T).
  ```

* **Wire.** For two distinct sites at distance `ℓ` and a nonzero matrix `M`,

  ```latex
  \pi(M)=\ell\,\log_2\operatorname{rank}(M).
  ```

  The upper bound is a rank decomposition into pure tensors plus `TP.sum` with `width_pair`.
* **Straight chain.** With gaps `ℓ_j`, prefixes `S_j` and `W = Σ_j ℓ_j`, the least cost of a single
  exact supply of `U` is `C(U) = Σ_j ℓ_j log₂ r_{S_j}(U)`, and

  ```latex
  \pi(T)=\inf_{k\ge1,\ T^{\otimes k}=\sum_i U_i}\ \frac{W}{k}\log_2\Bigl(\sum_i 2^{C(U_i)/W}\Bigr).
  ```

  The one-copy, one-term expression `C(T)` is always an upper bound but need not be the price: on
  three collinear sites with local dimensions `3, 9, 3` there is a tensor with
  `π(T) = 3 < 2·log₂ 3 = C(T)`.
* **General layouts.** For any valid width `W` of the output support,

  ```latex
  \pi_L(T)=\inf_{k,\ T^{\otimes k}=\sum_i U_i,\ W_i\text{ supplies }U_i}
  \frac{W}{k}\log_2\Bigl(\sum_i 2^{\mathrm{cost}(W_i)/W}\Bigr),
  ```

  so `π_L(T) < w` holds exactly when one finite block has
  `Σ_i 2^{cost(W_i)/W} < 2^{kw/W}`. Trees give the upper bound `Σ_e ℓ_e log₂ r_e`, and a
  decomposition into `R` pure tensors costs at most `W·log₂ R` (border rank included, by
  `TP.of_mem_zcl`).
* **Target.** The lifted target costs at most `w` by induction on `IsTarget` from `tp_wire` and
  `tp_triple`; under `RobustPrice` equality holds.
* **Directions.** On a single target wire every matrix costs at most `w`, so the direction
  condition at `w+d` is automatic there. It is not automatic in general: on four collinear sites
  with binary target wires (`w = 3`) there is an integral direction of price exactly `5`, while
  `g = d = 1`, `h = 2`, `B = 100` and `θ = 10⁻⁶` satisfy every hypothesis — the direction fails at
  `w + d = 4`.
* **Rate.** With `g ≤ d` the rate condition forces `θ < 1/4` and
  `d ≥ 400√θ/(1/2 − 2θ)`. The width cap `100` applies to the geometric length, not to the
  assembler's `d`; on a wire with `d = ℓ ≤ 100` the maximal rate is `((√5 − 2)/2)² ≈ 0.013932`, so
  a first-derivative readout needs `n ≥ 72`.

## 3. Padded injective lifts (Q3)

**Common parameters.** Sites `(0,0)` and `(100,0)`, an alphabet `A` of size `m`, `X = A × A`, all
signs `+1`, and

```text
ℓ = d = g = h = 100,   θ = 1/100,   w = 100·log₂ m,
B = max{100, ⌈log₂ max(m², |I|, N²)⌉}.
```

The rate condition reads `2dθ + 400√θ = 42 ≤ g/2 = 50`, `Width L.supp 100` holds with equality,
and every matrix on the wire layout costs at most `w`, so `hexpensive` holds. On a wire, cheapness
at `w − g` is exactly `rank ≤ m/2`.

**Root-degree atom.** `I = Q ⊕ P ⊕ {1}` and `m = max{2(|Q|+2), |P|+1}`. Each `q ∈ Q` is read once
on the diagonal and the unit `u` on all remaining diagonal positions; row one reads each `p ∈ P` at
least once off the diagonal, and every other off-diagonal position reads a fixed `p₀`. The target
is `Y_Q = Y_u = 1`, `Y_P = 0`. The lifted base is `J + diag(δ)`, where `J` is the all-ones matrix
and `δ_q = σ(q^{1/r}) − 2` at the `q`-positions and `0` elsewhere, so

```latex
\operatorname{rank} E(\sigma\circ a)=1+\#\{q\in Q:q\neq 2^r\},
\qquad
\pi\bigl(E(\sigma\circ a)\bigr)=100\log_2\bigl(1+\#\{q\in Q:q\neq 2^r\}\bigr)\le w-g .
```

Here `σ(q^{1/r}) = 2` holds exactly for `q = 2^r`, because the chosen radical is positive and `2`
is rational. The lifted direction has rank `m`, so its price is exactly `w`.

**Prime-power atom.** `I = Chars(N) × {0,…,N} × {base, dir}`; the base is `A_χ(r)` on its own tag
and `0` on the other, the direction `conj B_χ(s)` on its own tag and `0` elsewhere. With
`S = supp(a)`, `k = |S|`, `D_b = supp(b)`, `l = |D_b|` and two distinct common zeros `z₀, z₁` (for
instance the two tags at argument `0` for the principal character), take `m = max{2, 2k, |I|+1}`:
each element of `S` once on the diagonal, `z₀` at all remaining diagonal positions, the `l`
direction labels at `(j, j+1)` for `1 ≤ j ≤ l`, every still unread letter once in a free
off-diagonal position, and `z₁` in the rest; `Y = 1` on `S ∪ {z₀}` and `0` elsewhere. Then, in
every conjugate,

```latex
\pi(Ea)=100\log_2 k\ \le\ w-g,
\qquad
\pi(Eb)=100\log_2 l\ \le\ w ,
```

with a zero rank read as price `−∞`.

**Where the saving comes from.** The lift's freedom is exactly this: coordinates with `Y ≠ 0` may
be read only on the diagonal, coordinates with `Y = 0` only off it (or anywhere with sign `0`).
The constructions make the lifted base a low-rank matrix — `J` plus a sparse diagonal correction,
or a diagonal matrix — and the padding makes the threshold `m/2` exceed that rank.

## 4. Conjugation invariance (Q5)

**Transport of witnesses.** Let `τ` be a field automorphism of `ℂ`. In a `Supply` witness
`W.layout.Res (W.tensor ℂ) L T`, apply `τ` to the scalar and to every site-local kernel. The wire
tensor has entries `0` and `1`, which `τ` fixes; the cost, the summand count and all budget
comparisons are real and unchanged; finite sums and products commute with `τ`. The same network
therefore supplies `τ ∘ T` at the same cost, and the same holds for `ShortSupply`. Applying `τ⁻¹`
gives

```latex
\mathrm{TP}(L,T,p)\quad\Longleftrightarrow\quad \mathrm{TP}(L,\tau T,p).
```

Hence one embedding suffices for the price, and purity, every flattening rank, tensor rank, zeros
and the number of distinct coordinate values are invariant. Absolute values are not: the house
bound remains a separate obligation.

**The correct cyclotomic field.** Character values lie in `ℚ(ζ_e)`, where `e` is the exponent of
`(ℤ/N)^×` (or `ord χ` for a single character), not necessarily in `ℚ(ζ_N)`. Modulo `10` the unit
`3` generates a group of order `4`, a character can send it to `i`, and `i ∉ ℚ(ζ_10) = ℚ(ζ_5)`. The
orbit is `χ ↦ χ^k`, `k ∈ (ℤ/e)^×`; a vector indexed by all characters undergoes one simultaneous
permutation.

**Radicals.** An embedding sends `α_j − 1` to `ζ_r^{k_j} α_j − 1`. For an individual prime all `r`
choices occur (Eisenstein); for a perfect power there are fewer. Above a fixed
`σ_b : ζ_r ↦ ζ_r^b` the orbit is characterized by `ζ_r^{k·v} = σ_b(α^v)/α^v` for every `v` with
`α^v ∈ ℚ(ζ_r)`.

**Laurent parameters.** `τ` sends the lift at `t` to the conjugate lift at `τ(t)`, so the
*uniform* Laurent price over all `t ≠ 0` is invariant, as is evaluation at `t = 1`. A fixed
algebraic parameter need not be: at `t = i` the matrix `[[1, tα], [1, 1]]` has rank `1` for
`α = −i` and rank `2` for `α = i`. Site-additive degrees make all nonzero parameters equivalent by
local scalings; for algebraic inputs, testing one transcendental parameter suffices, and
closedness of the price sublevel extends the bound to all nonzero parameters.

## 5. The cheap locus and the bridge (Q4)

**(a) An exact support test.** Fix the allowed words `Ω ⊆ I^n` and `s = ⌊θn⌋`, and let `𝒱` be the
complex span of `splitPower(n,j,a,b)|_Ω` over `a ∈ cheapBase`, `b ∈ cheapDir` and `0 ≤ j ≤ s`. A
supported integral functional with all pair vanishings and `F(Y) ≠ 0` exists — ignoring the
coefficient bound — exactly when `Y^{⊗n}|_Ω ∉ 𝒱`. Necessity is immediate; for sufficiency one
solves the finite linear system over a number field, averages over its Galois group and clears
denominators.

**(b) What the padded families force.** In the root padding, with `y = 1` and `u = 1` the lifted
matrix is `J + diag(a'(q) − 1)`, of rank at most `|Q| + 1`, so `cheapBase` contains every integral
atom of the required house with `a'(p) = 1` for all `p ∈ P` and `a'(1) = 1`. Order-zero vanishing
forces the sum of `f` over the words with each fixed `Q`-multiset to vanish; for a bridge-supported
probe this is `M·1 = 0`, and at order `≥ 1` it is `M = 0`. Independently, the padded target has
`Y_P = 0`, so `F(Y) = 0` for every bridge-supported probe even at order zero. In the prime-power
padding, each multiset entirely in `S` has zero permutation sum; for shorter multisets one sets the
outside coordinates to `1`, and the resulting slice is `J` plus `k` diagonal corrections, which is
cheap only with the slack `k + 1 ≤ m/2`.

**(c) The obstruction, independent of padding.** In any entry-lift instance, let `a` be a cheap
base with `a_u ≠ 0`, and let the allowed words be one `Q` letter, one `P` letter and `n − 2`
copies of `u`. The target `Y`, with its unread coordinates replaced by roots of unity, is an
integral atom of house at most `1` whose lift is the lifted target, hence a cheap direction at
`w ≤ w + d`. For a functional `f` on the bridge support, `F(z) = u^{n−2} R(z)` with `R` homogeneous
quadratic, and

```latex
F(a+tY)=(a_u+tY_u)^{n-2}\bigl(R(a)+t\,D_YR(a)+t^2R(Y)\bigr).
```

Vanishing through order `2` gives `R(a) = 0`, then `D_YR(a) = 0`, then `a_u^{n−2}R(Y) = 0`; hence
`R(Y) = 0` and `F(Y) = 0`, contradicting `splitDot f 0 Y Y ≠ 0`. Interpolation over the unread
coordinates, which are free roots of unity, carries the conclusion back to the original `Y`. The
same argument works with any homogeneous quadratic in place of the bilinear form, and with
`F = u^{n−c}R_c` once the tested order is at least `c`. For a Laurent lift the target direction
must qualify uniformly in the nonzero parameter; a leading-target condition alone does not give
this.

**(d) Why the tested order is at least `2`.** In the padded instances the direction costs `w`, so
a word with `j` direction legs and `n − j` base legs costs `nw − (n − j)g`, and the `C(n,j)` words
of the `j`-th split power cost at most `nw − (n − j)g + 100·log₂ C(n,j)` by `TP.sum_finset` with
the width `100`. The rate condition and `d ≥ g` give `(n/2 − 2)g ≥ 400√n` in the first-derivative
regime `θn ≥ 1`, while `100·log₂ C(n,2) ≤ 200·log₂ n`; hence the `j = 2` split power is cheap at
`n(w − g/2)` as well, and the `Probe` interface tests orders `0`, `1` and `2` even when `θn = 1`.

**(e) Order one already suffices at the root-degree base.** For `r ≥ 2` and distinct prime labels,
orders `0` and `1` give `a_QᵀMY_P + Y_QᵀM1 = 0`. The numbers `1` and `q^{1/r} − 1` are
`ℚ`-linearly independent, so `MY_P = 0` and the target is not separated.

**(f) Boundary.** At order zero (`θ = 0`) a faithful root example with a bridge-supported
functional exists for the pair conditions. With a *zero* filler the obstruction disappears, but
then `F(a + tb)` vanishes to order `n − 2` at the cheap base and the first-derivative readout is
zero.

**Relation to MA15 and MA16.** MA15 kills the format-prescribed character probe through the full
perturbation family, and MA16 reduces probe compatibility to the proximity obligation and refutes
the package at `N = 20` under the gain budget. The obstruction of (c)–(d) is of a third kind: it
uses only the existence of a cheap base with nonzero filler and the fact that the target direction
is itself a cheap direction, and it needs no size or budget hypothesis.

## 6. Proximity at the chosen place (Q6)

**Product formula.** If `a₀` and `a_G` are both integral of house at most `2^B` and
`e = a_G − a₀ ≠ 0`, then for each nonzero coordinate difference, with `d_i = [ℚ(e_i) : ℚ]`,

```latex
2^{-(B+1)(d_i-1)}\ \le\ |e_i|\ \le\ e^{H-P},
\qquad
P\ \le\ H+(B+1)(d_i-1)\ln 2 .
```

With the budget `C/Δ ≤ P` (`C = D+F+4+H`, `Δ = θ' − θ`), each such degree must be at least
`1 + (C/Δ − H)/((B+1)·ln 2)`; a nonzero rational integral error forces `P ≤ H`. A common cyclotomic
field bounds `d_i` by `φ(e)`; a house bound alone bounds nothing.

**Directions.** The local estimate needs the vanishing through `θ'n` at `a₀` in *every* direction
`b + t·e` covered by its hypothesis; a single admissible `b` does not imply it. On a wire all
directions follow by interpolation in the direction coordinates, and for each `j`, `j + 1` distinct
parameters suffice.

**Fixed point.** If `a_G ∉ V_{w−g}`, closedness gives a positive distance. On the padded wire, with
`M_G = E a_G` and `R = ⌊m/2⌋`, every admissible approximation satisfies

```latex
s_{R+1}(M_G)\ \le\ \lVert M_G-Ea_0\rVert_{\mathrm{op}}
\ \le\ \lVert M_G-Ea_0\rVert_{\mathrm{Frob}}\ \le\ m\,e^{H-P},
```

so a positive `s_{R+1}` forces `P ≤ H + ln(m/s_{R+1})`; for `a_G = Y` this is `P ≤ H + ln m`.

**Moving points.** Thinness of the cheap locus and the grid obstruction alone give no uniform
separation. With `a_G = a₀ + (ζ_M − 1)Y` the perturbation has house at most `2` and size at most
`2π/M` at the chosen place, while the lifted determinant is a monic polynomial in `ζ_M − 1`, so all
sufficiently large `M` give full rank. For these moving examples the pair conditions can be met:
with `n = km + b`, `F_n(z) = det(Ez)^k z_i^b` and `Y_i = 1` vanishes to order at least
`k(m − R) > n/100` on the rank locus in all directions, `F_n(Y) = 1`, and the coefficients per
representative word are at most `(m!)^k ≤ m^n`, inside the assembler's bound.

**Not settled.** The question supplied no coordinates for a fixed `a_G` and no numerical budget for
that point; nothing here decides the proximity obligation for the actual Goldbach atom.

## 7. Corrections to `ATG.questions.md`

The question file carries three inaccuracies; it is left unedited.

1. **Faithfulness.** "The lift is faithful (`row` surjective)" is too weak: for each raw letter `i`
   there must be a position `x` with `row(x) = i` and `|sign(x)| = 1`. Otherwise the corresponding
   basis vector is killed by the lift.
2. **Cyclotomic field.** The coordinates need not lie in `ℚ(ζ_N)`; see §4.
3. **§5.8, prime-power padding.** The constraint for multisets of size `< n` needs the second slice
   and the slack `k + 1 ≤ m/2`. Without the slack it can fail: at `m = 2k` the principal minor on
   the `k` active positions and one spare vanishes on every cheap base but restricts on the slice
   to `∏_{i∈S}(z_i − 1)`, which separates the target. Such sizes occur, for example, at `N = 64`,
   `U = 2`, where the coordinates `r = 7, 9` are nonzero for all `32` characters and the recomputed
   support size is `k = 153`.

## 8. Verification and scope

* **Source.** `ATG-solutions.md` / `ATG-solutions.pdf` (17 sections, paper-level; the document
  states that it contains no Lean kernel check). The question is `ATG.questions.md`.
* **Independently re-derived here.** The automorphism invariance of `TP` (§4); the wire price
  formula in both directions (§2); the order-`0/1/2` expansion behind the obstruction of §5(c); the
  order-`2` price inequality of §5(d); the root-degree rank computation of §3.
* **Numerical checks.** Three-site example: prefix ranks `3` and `3`, entropy `1.5` on both cuts,
  `C(T) = 2·log₂ 3 ≈ 3.1699` against the price bound `3`. `N = 64`, `U = 2`: `k = 153`, with `r = 7`
  and `r = 9` nonzero for all `32` characters.
* **Kernel-checked inputs already in this repository.** `ma11b3a_smoke.lean` (negative-price
  rigidity, zero atom, singleton atom, a realizable instance with `w − g < 0`),
  `ma11b3b_rank_cut.lean` (cut factorization and `not_tp_gridT` on the two-letter unit wire),
  `ma2_house.lean` (the MA2.1 house bounds).
* **Kernel-checked outside this repository.** The constant-lift trivialization and the wire upper
  bound (a product of a site-`s` and a site-`t` function is pure; a sum of `|I|` such products
  costs `dist s t · bits I`; every tensor on the wire layout costs at most `w`) were checked
  against the library's own definitions in a scratch file. They are not added as files here.
* **Not claimed.** No Type-II estimate: a proof of `TP`-cheapness cannot close the Type-II estimate
  directly (§1.6). Nothing about the uniform thresholds or the principal character; no statement
  about the prime-power *bridge*, whose polarization node `signed-bridge` is dead (MA16 §8); no
  formalization of the padded constructions.

## 9. Resulting status

```text
Character-atom model (MA2)
├── house-bounds          Uniform all-conjugates house bounds             verified (MA2.1)
├── tp-cheapness          All-conjugates TP-cheapness at w−g and w+d      price question answered (MA17);
│                        open as an obligation toward Type-II: the cheap locus so created rules
│                        out a bridge-supported probe, and a proof of TP-cheapness cannot close
│                        Type-II directly
├── signed-bridge         Shared-character polarization / signed bridge    dead, unchanged
├── rank-one-hvan         Full perturbation-family vanishing at θ'         closed (MA15)
└── probe-compatibility   Compatibility with the assembler's probe         closed (MA16)
```

`ATG.json` and `ATG.html` are not re-synchronized by this milestone: the node `tp-cheapness` still
reads `unstarted` there. The status change to record is the one displayed above — the price
question answered, the node **not** closed as a route to Type-II — with the scope qualifiers of
§1.6, §5 and §6.

---

# MA18 — independent audit of `ATG-bridge.tex` / `ATG-bridge.pdf`: all five conditions hold as written, and no mathematical error was found

**Milestone type:** independent paper-level mathematical audit of an external construction document.
No new Lean declaration, kernel-checked statement, numerical claim or Type-II estimate is introduced.
The audit re-derives the load-bearing steps from the definitions reproduced in `ATG.constructions.md`
§2, reruns every displayed constant, and checks the document's reading of the framework against the
library sources in this repository. `ATG-bridge.tex` and `ATG-bridge.pdf` are the same document
(confirmed by extracting the PDF text against the source); the audit reads the source.

## 1. Verdict

`ATG-bridge.tex` is **sound as written**. No false computation, no false structural claim, and no gap
affecting a conclusion was found. The central assertion holds: the tuple of §01 satisfies all five
conditions of `ATG.constructions.md` §5 — with Condition 3 in its *limiting* form — while
`|T^×(20)| = 2.6344 > 2 = εN`. The written conditions therefore do not imply the arithmetic estimate
in the limiting-bridge case, and the document's account of why (§04, §05) is correct. Five
imprecisions are recorded in §3; none of them changes a displayed inequality or a conclusion.

## 2. What was checked and confirmed

**Arithmetic and readout.** `U = ⌊20^{1/5}⌋ = 1`; the only surviving pair is `(m,n) = (3,3)`;
`a_3 = μ(3) = −1`; `T^×(20) = −ln 3 · ln 11 = −2.6343572136…`; `φ(20) = 8`; `C = 33·32·8 = 8448`;
`|T^×(20)| > 2 = εN` because `ln 3 > 1` and `ln 11 > 2`. `|supp f| = 33·32 = 1056`, and

```latex
\operatorname{splitDot}(f,1,a_r,b_r)=-8\cdot1056\cdot\alpha_r^{32}\beta_r
   =-C\,(3^{1/r}-1)(11^{1/r}-1),
\qquad
\lim_{r\to\infty}\frac{r^2}{C}\operatorname{splitDot}(f,1,a_r,b_r)=-\ln 3\,\ln 11 .
```

The exponent `32` is right: `a_r` carries `α_r` on **both** `u` and `q`, so 31 fillers plus the
`q`-slot give `α_r^{32}`. The limit was checked to 12 digits.

**Condition 1 (atom).** `(X^{32}+1)^r − 3` and `(X+1)^r − 11` are monic with integer coefficients and
annihilate `α_r`, `β_r`; every conjugate satisfies `|σα_r|^{32} ≤ 1+3^{1/r} ≤ 4` and `|σβ_r| ≤ 12`, so
all house bounds hold against `2^B = 2^{100}`; `card I = 4`, `card X = 2^{14} ≤ 2^{100}`, `100 ≤ B`.

**Condition 2 (price).** `M(Y) = I_{128}` is the wire indicator, so `IsTarget` gives price
`100·log₂ 128 = 700 = w`. The nonzero matrices `M(a₀)`, `M(b_r)`, `M(a_r)` have ranks `1, 1, 128` and
prices `0, 0, 700` in every embedding (`σ(α_r) ≠ 0`, since `(X^{32}+1)^r − 3` has no zero root). The
lift is injective with nonzero signs, every matrix on the wire costs at most `700`, giving
`w+d = w+h = 1300`, and `Width L.supp 100` holds by `width_pair`.

**Hypotheses of `Multiplicity.lift`.** `0 < g = d = h = 600`, `1 ≤ d`, `0 ≤ θ = 1/8 ≤ 1/2`, and the rate
test `2dθ + 400√θ = 150 + 100√2 = 291.4214 < 300 = g/2`; `B ≥ 100`, `card I, card X ≤ 2^B`.

**Condition 3 (bridge).** `F(x) = −C x_u^{31}x_qx_p` and `F(Y) = −8448 ≠ 0`. For every cheap
`x = (0,s,t,0)` and **every** direction `v`, `F(x+λv)` is divisible by `λ^{31}`, so orders `0…30`
vanish in every direction — covering `⌊θn⌋ = 4`, the order-2 test along the target direction, and the
whole perturbation family. `F(a₀+λY) = −Cλ^{32}(1+λ)` exactly. The height `8 = e^{Fn}` is below
`2^{10^6·B·h·n/g}`.

**The stronger tensor test (full `Probe.annihilate`).** `VᵀM(x)V = 2x_u I_{63}` holds exactly, with
`VᵀV = 2I_{63}` and `VᵀSV = 0`. The compression of the letterwise lift of `Z` is
`2^{31}Z(i)I_{63^{31}}` for `i ∈ supp f`; this was checked densely on scaled models (alphabet 8 with
3 fillers, alphabet 4 with 3 fillers, and a signed §06 variant), and in each case only the designated
word survives. The grouped rank cap is `2^{n(w−g/2)/100} = 2^{132} = 16^{33}`, and
`63^{31} = 2^{185.30} > 2^{132}`.

**Condition 4 (cheap locus).** `rank S = 128 ≥ 64`; `x_z ≠ 0` forces `rank M(x) ≥ 32 > 2`; `x_z = 0`
with `x_u ≠ 0` forces `rank ≥ 126 > 2`; so the cheap base locus is exactly `{(0,s,t,0)}`. It contains
`a₀`, excludes `a_r`, and misses every full product grid of side `≥ 2` because the `u`-fibre is `{0}`.
The affine-subspace obstruction of `ATG.constructions.md` §5(4) needs `a_{0,u} ≠ 0` and does not apply.

**Condition 5 (proximity and budget).** `‖a_r − a₀‖_∞ = α_r = e^{H−P_r}`;
`P_min = (33·102 + 3 + 31 − 4) ln 2 = 3396 ln 2`; `α_r^{32} = 3^{1/r} − 1 ≤ 2/r` for every `r ≥ 1`;
so `r ≥ 2^{1+32(3396−100)} = 2^{105473}` suffices.

**Internal derivations.** §02's wire price formula `ℓ·log₂ rank` (cut factorization, then
`ShortSupply` with Kronecker powers: `R^k ≤ 2^{ηk}2^{(p+η)k/ℓ}`); §03's exponent — with `θ'n = 30` and
readout `j = 1`, `(θ'−θ)n = 29`, and `P_r = H + (1/32)ln r + O(1)`, `norm_splitDot_step` gives a
scaled bound `≍ r^{2−29/32} = r^{1.09375}` (measured `1.09375`), so the decay argument of
`ATG.constructions.md` §5(3)(iii) does not apply; §04's `|L|/C_N ≤ 2^{n−2}e^{K−P}/φ(N)` (telescoping,
`n(n−1)` direction/difference pairs), the boxed `(*)`, and the price bound
`n(w−g)+jg+100log₂C(n,j) ≤ n(w−g/2)` for `j = 1, 2`; §05's `|L| ≤ ne^{K−(n−3)P}` and
`|sL|/C_N ≤ εN e^{−(n−4)P}/((n−1)2^{n−2}) → 0` uniformly for `n ≥ 5`, the wire version
`|L| ≤ n2^{n−1}e^{K−2P}`, and the rates `P ≤ (2/(n−2))ln r + O(1)` and `P ≤ (ln r)/32 + O(1)`;
§06's `(w−g)/100 = log₂ J` and `2^{(w−g/2)/100} = 8J^{3/2}` (both exact), `⌊(m−J)/2⌋ ≥ 31J²`,
`(31J²)^{31} > (8J^{3/2})^{33}`, the four limits, and `r²L_r/C_N → T_M` (checked on a multi-entry `M`
with signs).

## 3. Imprecisions found (none affects a conclusion)

1. **§04, "The house assumption on `a₀` even permits dropping the factor `2^{n−2}`."** The telescoping
   leaves slots holding either `a` or `a₀`, so dropping the factor needs the house bound on **both**,
   not on `a₀` alone. Both are Condition 1 hypotheses, so the displayed inequality and everything
   downstream are unaffected; the corrected statement gives `|L| ≤ n(n−1)e^{K−P}`.
2. **§06, "The normalization issue persists for this entire family."** This presumes `T_M ≠ 0`. For an
   arbitrary nonzero integer matrix `M`, `Σ M_{qp} ln q · ln p ≠ 0` is not known unconditionally — it is
   a degree-2 relation among logarithms, beyond Baker's theorem. The arithmetic instance is fine:
   `T^×(20) = −2.6344 ≠ 0`.
3. **§02, the price formula "including its powers grouped by site".** This is asserted in a
   parenthetical; only the single two-site matrix case is proved. The extension is true and tight: the
   33-fold wire indicator has grouped rank `128^{33} = 2^{231}` and price `33·700 = 23100`.
4. **§06, the compression size `⌊(m−J)/2⌋`.** This presumes the `m−J` copies of `x_u` occupy the first
   `m−J` diagonal positions, as in §01's layout. It is a free choice of the construction but is not
   stated.
5. **§03, "fix a supported word `i`".** The formula `2^{31}Z(i)I_{63^{31}}` holds for words in `supp f`
   (one `q`, one `p`, 31 `u`, no `z`); for a word containing `z` the compression is `0` because
   `VᵀSV = 0`, and for a different number of fillers it is `2^{#u}I_{63^{#u}}`. Only `supp f` is needed
   for the annihilation clause, so the conclusion stands.

A convention to keep in mind when comparing with the question file: the document's limit is
`lim (r²/C)·L_r = T^×(20)`, whereas `ATG.constructions.md` §5(3)(ii) writes `T^× = lim r²·splitDot`
with no prefactor. The document flags this and supplies the fix `β_r ↦ 11^{1/(Cr)} − 1`, which
preserves the price, house and proximity checks.

## 4. Framework reading, checked against the library in this repository

The document's use of the framework matches the sources symbol for symbol:

* `Transcendence/src/OAI/NumberTheory/Transcendence/Tensor/Dual/SplitPower.lean` — `splitPower`,
  `splitDot`, `PairVanishes` as used.
* `.../Probe.lean` — the `Probe` structure; `f` carries no symmetry requirement.
* `.../Multiplicity.lean` — `cheapTest`, `cheap_split`, `pair_vanishes`, and `eventually_probe`, whose
  conclusion is `Probe I Y (cheapTest L E w g) (B+1) (10^6*B*h/g)`, matching the document's height
  remark.
* `.../SplitPowerLocal.lean` — `norm_splitDot_step` is exactly
  `‖splitDot f j a b‖ ≤ exp((c(D+F+4)+H−(θ'−θ)P)·n)` with
  `hvan : 0 < P → ∀ t, PairVanishes f θ' (a−e) (b + t•e)`, so the document's use (`c = 1`,
  `(θ'−θ)n = 29`, perturbation family) is the library's own statement.

One genuine improvement over the library is worth recording: §04 charges only `g` per directional
slot, because it pairs the cheap base with the **target** direction (price `≤ w`) rather than with a
cheap direction at `w+d` — the library's `cheap_split` charges `2d`. That is what makes the order-2
test available at first-order eligibility (`1 ≤ θn` with `⌊θn⌋ = 1`).

## 5. Verification method and scope

* **Independently re-derived here.** The readout and its limit; the wire price formula in both
  directions, including the `ShortSupply` step; the cheap-locus rank computation; the compression
  identity `VᵀM(x)V = 2x_u I_{63}`; the `norm_splitDot_step` exponent; the §04 budget algebra; the §05
  theorem bounds; the §06 parameter and limit calculations.
* **Numerical checks (scratch, not added as files).** `/tmp/opencode/check_bridge.py`,
  `check_bridge2.py`, `check_compression2.py`: rank of `S`, the 64 row differences, the compression
  identity on scaled models, the rank comparison, the budget constants, the rate condition, and the
  §06 limits at `s_r = 2^k` with `r = s_r^{32}`.
* **Cross-checked against the library.** The four files listed in §4, read directly.
* **Not claimed.** No Type-II estimate; no statement about `rawTypeII N = o(N)`; no formalization of
  the construction; no claim that the five conditions are unsatisfiable in the *exact*-bridge case.
  The document's own scope is respected: it gives a counterexample to the implication in the
  limiting-bridge case and "no asymptotic bound on `rawTypeII N`".

> **Status update (2026-12-22): the §05 no-go is now kernel-checked, and `ATG.json` records the
> closure.** `ma18_nogo.lean` (Lean 4.36.0, 0 `sorry`, axioms `[propext, Classical.choice, Quot.sound]`;
> checked with `lake env lean ma18_nogo.lean`, not a lakefile root) proves
> `rate_forces_theta_lt_quarter`, `rate_forces_n_ge_five`, `splitPower_one_eq`,
> `norm_prod_erase_le`, `ma18_derivative_bound`
> (`‖splitDot f 1 a b‖ ≤ n·e^{n(D+F+H)−(n−3)P}` for any probe whose support has at least `n−2`
> fillers per word), `ma18_normalized_bound`
> (`|s|·‖L‖/(n(n−1)φ(N)) ≤ εN/((n−1)·2^{n−2})·e^{−(n−4)P}` under the budget `(*)`), and
> `ma18_nogo_tendsto` (`s·L/C_N → 0` along any family with `|s| → ∞` satisfying `(*)`).
> `ma18_bridge_audit.lean` (same toolchain, 0 `sorry`) kernel-checks the audit's arithmetic and
> algebraic core: `T^×(20) = −log 3·log 11 < −2`, `φ(20) = 8`, `33·32·φ(20) = 8448`, the 1056-word
> bridge probe, `splitDot f 1 a_r b_r = −8448·α³²·β`, `F(a₀+tY) = −8448·t³²·(1+t)`, the vanishing
> orders `0…30` at every cheap base, the limit `r²·splitDot/8448 → −log 3·log 11`, and
> `63³¹ > 2¹³²`. Two clauses above are superseded by this. The "no formalization of the
> construction" clause: what remains paper-level is the framework-facing part — the actual rank of
> `S`, the compression identity `VᵀM(x)V = 2x_u I₆₃`, the house and integrality checks, the full
> `Probe.annihilate` clause, and (as a hypothesis of the no-go) the §04 filler consequence
> `a₀ u = 0`. The "not re-synchronized" clause: `ATG.json` now records `non-pair-supported` as
> `dead` with this evidence, `specialized-assembly` and `log-independence` carry the MA18 scope
> notes, and `meta.updated` reads `2026-12-22`; `ATG.html` is still not re-synchronized.

## 6. Resulting status

```text
ATG-bridge.tex / ATG-bridge.pdf (external construction document)
├── example satisfies Conditions 1–5 as written          verified (MA18), limiting form of Condition 3
├── full Probe.annihilate via the 63-compression          verified (MA18), paper-level
├── five conditions ⇒ |T^×(N)| ≤ εN                       refuted in the limiting-bridge case (MA18)
└── exact-bridge case                                     untouched; no example either way
```

No node of the status tree in MA17 §9 changes: this milestone audits an external document and adds no
new route. `ATG.json` and `ATG.html` are not re-synchronized by this documentation-only audit, and no
production module, trusted import list or platform catalogue was changed.

---

# MA19 — the bilinear Kloosterman route: a mechanism with power-saving leverage, and why the tensor-price framework is a reformulation

**Milestone type:** literature research plus a derived structural observation. No new Lean declaration,
kernel-checked statement or Type-II estimate is introduced. Two kinds of content are kept separate
throughout: (a) **established mathematics**, cited to its source; (b) **derived observations**, computed
here from `ATG-bridge.tex` §05 and marked as needing independent checking. Preprint claims by third
parties are reported as such and are not relied on. Sources were located with the local `searchtool`.

## 1. Verdict

The bilinear Kloosterman mechanism (Deshouillers–Iwaniec, and Bombieri–Friedlander–Iwaniec's use of it)
is a genuine alternative to the ATG tensor-price framework, and it differs from it in the one way that
matters: it gives a **power saving for a bilinear form with arbitrary coefficients**, whereas the
tensor-price framework's own estimate yields a budget window that is nonempty exactly when the estimate
already holds. The parity problem is not a no-go for this mechanism (Friedlander–Iwaniec's asymptotic
sieve broke it with a bilinear forms condition). The obstacle for our sum is therefore not conceptual:
it is putting `rawTypeII N` into Kloosterman form with well-factorable moduli in a range where the saving
beats the main term. That is a concrete, checkable task, and it is the recommended next step. It would
replace the ATG framework rather than repair it, and most of the verified Lean machinery would not
carry over.

## 2. Derived observation: the tensor-price framework gives no leverage

`ATG-bridge.tex` §05 gives `|L| ≤ n·e^{K−(n−3)P}` for the single-filler bridge support with `a₀u = 0`,
where `L = splitDot f 1 a b`, `K = n(D+F+H)` and `C_N = n(n−1)φ(N)`. Solving that bound for the estimate
we want:

```latex
\frac{|s|\,|L|}{C_N}\le\varepsilon N
\quad\Longleftarrow\quad
\ln s \;\le\; (n-3)P - K + \ln\!\bigl(\varepsilon N (n-1)\varphi(N)\bigr),
```

while a nonzero bridge `s·L/C_N → T^× ≠ 0` forces, from the same bound,

```latex
\ln s \;\ge\; (n-3)P - K + \ln\!\bigl(C_N|T^\times|/n\bigr) + o(1).
```

The two are compatible exactly when `|T^×| ≤ εN`. On a wire with the full probe the same computation
with `|L| ≤ n·2^{n−1}·e^{K−2P}` gives the analogous window. So:

* the framework's conditions, with the budget in the estimate's own form, **imply** the estimate;
* the budget window is **empty whenever the estimate is false** (at `N = 20`, `ε = 1/10`: `|T^×| = 2.634 > 2`);
* `ATG-bridge.tex`'s boxed `(*)` is `P ≥ K + (n−2)ln 2 + ln(|s|/(εNφ(N)))`, stronger by roughly a factor
  `n−3`, so its §05 no-go uses a budget stronger than the framework's own estimate requires.

This is a reformulation in the sense of MA1 §2 (M276): the construction problem is not easier than the
estimate. It is stronger than the source document's no-go, and it is **derived here, not stated in the
source**; it should be checked before being relied on.

**Tightness, and why the example fails (same derivation, continued).** The framework's estimate is a
triangle-inequality bound over words and slots: it ignores the signs of `f` and of the coordinates, and
it over-counts. Write the tightness as `ρ = |L| / (n·e^{K−(n−3)P}) ≤ 1`. Combining the estimate with the
bridge `s·L/C_N → T^×` gives `s·n·e^{K−(n−3)P}/C_N = |T^×|/ρ`, so the framework's bound on the target is
`|T^×|/ρ`, and proving `|T^×| ≤ εN` through it requires

```latex
\rho \;\ge\; \frac{|T^\times(N)|}{\varepsilon N} .
```

An absolute bound therefore proves only what its tightness allows. This is the ATG-form of the
observation, made in a different architecture by the Arneth preprint, that absolute estimates cannot
prove Goldbach when signed compensation must be preserved: here there are no sectors, and the loss is
measured by `ρ` instead. In the `ATG-bridge.tex` §01 example there is **no sign cancellation at all**:
`f = −8` on every bridge word and `splitPower n 1 a_r b_r i = β_r α_r^{32}` is the same value for all
1056 words, so every term is equal and same-signed. The bound is loose for other reasons: it counts
`card(I)^n = 4^{33} ≈ 2^{66}` words against 1056, sums over `n = 33` differentiated slots against one
active slot (`b_u = b_q = 0`), and charges `e^H = 2^{100}` per coordinate against `|a_q| = α_r` and
`|b_p| = β_r`, both tiny. Hence `ρ → 0`, which is exactly why the example fails the sharp budget while
satisfying the written one. The design constraint this isolates is **saturation**: a working construction
needs `ρ` bounded below, i.e. coordinates near `e^H`, support count near `card(I)^n`, and a nearly
cancellation-free readout. For the asymptotic goal the condition softens: if `|T^×(N)| = o(N)` then
`|T^×(N)|/(εN) → 0`, so any family with `ρ` bounded below works for large `N` — the requirement is a
family whose tightness does not collapse, not a tight one.

## 3. Established: the exact-bridge blocker is a famous open conjecture

The exact form of Condition 3(ii) needs `T^×(N) ∈ qbar`, i.e. an algebraic value for a quadratic form
in logarithms of primes. The literature places that beyond current reach:

* **Waldschmidt**, *Variations on the six exponentials Theorem* (`hal-00411315`), asks exactly whether
  `λ₁₁λ₂₂ − λ₂₁λ₁₂` is transcendental for a `2×2` matrix of logarithms of algebraic numbers with
  independent rows and columns, and records that it follows only from the conjecture of algebraic
  independence of logarithms (his Conjecture 1.1; Consequence 1.10 states the determinant is not in
  `L̃` under that conjecture).
* The sharpest unconditional result in that direction is **Roy's Strong Six Exponentials Theorem**: a
  `2×3` matrix with entries in `L̃` (linear combinations with algebraic coefficients of `1` and
  logarithms of algebraic numbers), whose rows are linearly independent over `qbar` and whose columns
  are linearly independent over `qbar`, has rank `2`. Partial results on quadratic relations among
  logarithms exist, but not the statement needed here.
* For the single-product case `T^×(20) = −ln 3·ln 11` the question is the algebraic independence of two
  logarithms — the **weak Schanuel conjecture**. Under Schanuel, `log 2` and `log 3` are algebraically
  independent, so `(log 2)(log 3)` is transcendental; unconditionally it is open.

So the exact-bridge route is blocked at the level of Schanuel, not by a gap in the framework. Recorded
in `ATG.json` at `log-independence` with these citations.

## 4. Established: the bilinear Kloosterman estimate

In the form used by **Bombieri–Friedlander–Iwaniec, Lemma 1**, built on Deshouillers–Iwaniec's
Kuznetsov trace formula and spectral large sieve for Maass cusp forms (exposition in
Iwaniec–Kowalski, Ch. 16). Let `C ≥ 2`, `M, N ≥ 1`, let `w(c)` be a signed **well-factorable** weight of
level `C` supported on squarefree `c ≤ C`, and let `W` be smooth on `[1,2]` with bounded derivatives.
Then for **arbitrary** complex sequences `α_m` (`m ∈ (M,2M]`) and `β_n` (`n ∈ (N,2N]`), and any `ε > 0`,

```latex
\sum_{c\ge1}\frac{w(c)}{c}\,W\!\left(\frac{c}{C}\right)
\sum_{\substack{m,n\\(mn,c)=1}}\alpha_m\beta_n\,S(m,n;c)
\;\ll_{\varepsilon,W}\; C^{1/2+\varepsilon}\,\|\alpha\|_2\,\|\beta\|_2 .
```

Only the `L²` norms of the coefficients enter. A bound that saves a power of the modulus for arbitrary
coefficients is exactly the kind of leverage §2 shows the tensor-price framework lacks.

## 5. Established: the parity barrier is not a no-go for this mechanism

The Friedlander–Iwaniec **asymptotic sieve** broke the parity barrier by imposing a strong *bilinear
forms condition* (their proof of primes of the form `x² + y⁴`), with Vaughan's identity as the
combinatorial engine. "Type-II information beyond ordinary sieve distribution" is therefore precisely
what this machinery supplies. For the Goldbach Type-II error specifically, the Kloosterman/Weil route
gives a `√b` saving per pair `(a₁,a₂)` but needs averaging over pairs, and the published assessment of
that approach is that it is **blocked at GL(2)** — i.e. it needs exactly the Kuznetsov/large-sieve input
of §4. So the work is not finding a saving; it is obtaining the Kloosterman form in a usable range.

## 6. The concrete task

Write `rawTypeII N` in Kloosterman form and test it against the hypotheses of the §4 estimate:
well-factorable moduli, coprimality `(mn,c) = 1`, the modulus range `C`, and the `L²` norms of the
coefficients. Either the hypotheses hold and the estimate yields a power saving, or the computation
identifies exactly where the range fails. Both outcomes are information the tensor-price route cannot
provide. A preprint programme (Borros Arneth, *PIHR-Goldbach-XXXVII*, Zenodo 23362277) claims a
reduction of the signed Type-II operator to packets `Σ_A α_A Σ_k γ_k e_p(aA k̄)` by Poisson summation;
that claim is **unverified preprint material** and should not be used as an input.

## 7. Verification method and scope

* **Sources.** Waldschmidt `hal-00411315` (Conjecture 1.1, Consequence 1.10, and Roy's theorem quoted as
  Theorem 2.1); Bombieri–Friedlander–Iwaniec Lemma 1 as restated in the literature with the
  Deshouillers–Iwaniec spectral input; Friedlander–Iwaniec on the asymptotic sieve and the parity
  barrier; the Deshouillers–Iwaniec 1982 paper as the source of the large sieve inequalities.
* **Derived here.** The sharp-budget calculation of §2, and the compatibility condition `|T^×| ≤ εN`.
* **Not relied on.** The Arneth preprint series (Zenodo), reported for context only.
* **Not claimed.** No Type-II estimate; no proof that the Kloosterman form of `rawTypeII N` satisfies
  the §4 hypotheses; no statement that the ATG framework is formally inconsistent — only that its
  estimate gives no leverage in the sense of §2.

## 8. Resulting status

```text
Mechanism choice for the Type-II sum
├── tensor-price / probe framework (ATG)     reformulation: budget window ⇔ the estimate (MA19 §2, derived)
├── exact bridge                             blocked by Schanuel-level transcendence (MA19 §3)
├── bilinear Kloosterman (DI / BFI)          established power-saving mechanism; open task is the
│                                            Kloosterman form of rawTypeII N (MA19 §4–§6)
└── parity problem                           not a no-go for the Kloosterman mechanism (MA19 §5)
```

`ATG.json` is not restructured by this milestone: the Kloosterman route is not yet a node there. The
`log-independence` node now carries the citations of §3. No production module, trusted import list or
platform catalogue was changed.

---

# MA20 — `Pressure/Sector` read from the source: the two obstructions that closed tensor-dual are absent by construction, and the literal character atom is admissible

**Milestone type:** source-level reading of the `Pressure/Sector` framework in this repository. No new
Lean declaration, kernel-checked statement or Type-II estimate is introduced; the sector calculus was
already discharged, and this milestone only reads it. The conclusion is a change of emphasis: the most
promising open route is `pressure-goldbach-bridge`, and the reason is structural rather than numerical.

## 1. Verdict

`Pressure/Sector` does not share the two obstructions that closed the tensor-price (`Tensor.Dual`)
route of MA18–MA19. Its coefficients are **arbitrary field elements**, with no integrality, house or
algebraicity requirement anywhere in the development, and its budget sits on the **log-valuation of
multipliers** rather than on the Archimedean size of the output. Consequently the **literal character
atom** — the one whose coordinates contain `Λ(r) = log p`, which fails ATG Condition 1 outright — is
admissible there, and that atom is exactly the one carrying the **kernel-checked exact bridge** of MA10.
No limit, no multiplier and no Schanuel-level transcendence input is needed for the bridge itself. The
remaining work is an encoding and a pressure bound, and it is decomposed into four new nodes in
`ATG.json`.

## 2. What the sector is

`ERH/src/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Defs.lean`:

* a graded array is `Graded K L X I` with `label : View Plane L`, `row : X → Plane`, `tap : I → Plane`,
  `score : Deg X I →+ ℝ` and `coeff : L → Deg X I → K`;
* `PlanePrice v = Price Flat.width v` (`Price/Defs.lean:68`), where `Price` extends `FlexPrice`
  and `FlexPrice` carries the field `ultra : IsNonarchimedean v` (`Price/Defs.lean:39`), so **only
  nonarchimedean `v` is admissible**; the Archimedean case is not in scope. *(This corrects the
  first reading of this bullet; see MA20.2 §1.)*
* `rate p n d = (cost p n d + score d)/n` and `pressure p = ⨆` over `n > 0` and degree words `d` with
  nonzero sector of that rate.

The sector calculus `Laws` (`prod`, `finite`, `reindex`, `label`, `face`, `diagonal`, `kernel`,
`kernel_copy`, `convex`, `translate`, `wire`) is **discharged** in `Pressure/Sector/Proof.lean`. The
`Tag/Dwork.lean` and `Tag/ArtinHasse.lean` files confirm the p-adic content (Dwork slope `(p−1)/p²`,
Artin–Hasse exponential).

## 3. The two obstructions are absent

**(a) No coefficient arithmeticity.** A grep of the whole `Pressure/` tree for `IsIntegral`, `house` and
`IsAlgebraic` returns nothing. `coeff` is an arbitrary element of `K`. ATG Condition 1 — algebraic-integer
coordinates with house `≤ 2^B`, which forces `splitDot f 1 a b` to be an algebraic integer and therefore
forces the bridge to be a limit — has no analogue here.

**(b) Budget on the valuation.** The `diagonal` law (`Sector/Law.lean`) charges
`b.score e + Real.log (v (u (r e))) ≤ a.score (r e) + η`: the score pays the **log-valuation of the
multiplier**, not the Archimedean size of the coefficients. This is the mechanism MA1 §3.2 already
credited with escaping M270's same-entry obstruction. The budget half (`Transform.pick`, `Transform.bound`,
`Graded.count`, `repeat_rate`) is verified and gives an `o(N)` cost.

## 4. Consequence: the literal character atom is a candidate

`ATG.constructions.md` §3 records that the literal atom `I = Chars(N) ⊕ {1}`, `a(χ) = D_χ`,
`b(χ) = conj P_χ`, `a(1) = 1`, `b(1) = 0` has **no house at all**, because `D_χ = Σ_r Λ(r)A_χ(r)`
contains `Λ(r) = log p`, which is transcendental; by Baker's theorem its coordinates are algebraic only
when they vanish. That is precisely why it fails ATG Condition 1 and why the ATG bridge had to be a
limit. In `Pressure/Sector` no such requirement exists, so the same atom is available, and with it the
**exact** identity of MA10 (`ma10_bridge.lean`, kernel-checked):

```latex
\operatorname{splitDot}(f_0,1,a,b)=n(n-1)\,\varphi(N)\,T^\times(N).
```

So the two routes differ at the bridge itself: tensor-dual needs a limit of algebraic readouts (and
MA19 §2 shows its budget window then collapses onto the estimate), while the sector framework can in
principle use an exact algebraic-encoding-free readout.

## 5. Correction of the MA19 hypothesis

MA19 §1's suggested reason to read this sector was the ultrametric cost constant `c = 0` of
`SplitPowerLocal` (`ArchCost`). That constant belongs to the `Tensor.Dual` framework, not to
`Pressure/Sector`; the sector's advantage is not that constant but the two structural facts of §3. The
prediction was directionally right (the valuation side matters) and wrong in mechanism.

## 6. Decomposition of the remaining task

Four nodes are added under `pressure-goldbach-bridge` in `ATG.json`:

1. **`pressure-literal-encoding`** — encode `I = Chars(N) ⊕ {1}` with the MA10 coefficients as a
   `Graded` array: label view, degree legs, score, and `coeff(χ,·) = D_χ`, `coeff(1,·) = 1` on the base
   side, `conj P_χ` on the direction side.
2. **`pressure-absolute-value`** — decide which `v` the encoding needs: only nonarchimedean `v` is
   admissible (`FlexPrice.ultra`), and the budget law pays `Real.log (v u)`, so the choice determines
   the score arithmetic. **Closed in MA20.2** with `v = trivAV ℂ`.
3. **`pressure-literal-rate`** — compute the sector rate and pressure of that encoding using the
   discharged `Laws`, in particular the `o(N)` budget half. **Closed in MA20.3**: for the bare
   encoding and any `p : PlanePrice (trivAV ℂ)` the value is exactly `0`.
4. **`pressure-final-assembly`** — connect the resulting pressure bound to `rawTypeII N = o(N)`;
   this connection is the node's real content and is not supplied by the calculus alone.

## 7. Verification method and scope

* **Read directly.** `Pressure/Sector/Defs.lean` (the `Graded` structure, `cost`, `rate`, `pressure`),
  `Pressure/Sector/Law.lean` (the `Laws` fields and the `Real.log (v u)` budget term),
  `Pressure/Sector/Proof.lean` (the discharged calculus), `Pressure/Sector/Comparison.lean`
  (`Transform.pick`), `Price/Defs.lean` (`PlanePrice`, `ultra`), and the `Tag/Dwork.lean` header.
* **Grep evidence.** No `IsIntegral`, `house` or `IsAlgebraic` anywhere under `Pressure/`.
* **Bridge input.** MA10 (`ma10_bridge.lean`) is kernel-checked and unchanged.
* **Not claimed.** No encoding is constructed here; no pressure bound is computed; no statement that a
  pressure bound yields `rawTypeII N = o(N)`; no Type-II estimate. The sector is large and only the
  files listed above were read.

## 8. Resulting status

```text
Pressure/Sector route
├── laws + o(N) budget half          verified (unchanged, K-OAI)
├── coefficient arithmeticity        not required by the framework (MA20 §3a)
├── literal character atom           admissible; exact MA10 bridge available (MA20 §4)
└── pressure-goldbach-bridge         pending, decomposed into four nodes (MA20 §6)
```

`ATG.json` gains the four nodes of §6 under `pressure-goldbach-bridge`, whose summary now records that
the ATG Condition-1 obstruction does not apply. No production module, trusted import list or platform
catalogue was changed.

> **Status update (MA20.1):** the bare explicit `Graded` encoding and its sector support for
> `pressure-literal-encoding` are now kernel-checked in `ma20_literal_encoding.lean`; see MA20.1.
> The absolute value, pressure calculation, and final assembly items 160–162 are unchanged.

---

# MA20.1 — Item 159: explicit `Graded` array for the literal character atom and its sector support

**Milestone type:** Lean formalization of the bare explicit `Graded` array and its exact sector support
for `pressure-literal-encoding` (Item 159). The file `ma20_literal_encoding.lean` (namespace
`B1B1Port.MA20`, Lean 4.36.0 with the pinned Mathlib and the existing `Pressure/Sector` library,
zero `sorry`, axioms only the usual `propext`, `Classical.choice`, `Quot.sound`) is checked with
`lake env lean ma20_literal_encoding.lean`. No new pressure bound, absolute value, rate estimate, or
Type-II conclusion is claimed.

## 1. The explicit array

Let `Chars(N)` be `DirichletCharacter ℂ N` and write the literal atom index as

```text
CharAtomIdx N = Option (DirichletCharacter ℂ N) = Chars(N) ⊕ {1},
```

with `none` representing the unit coordinate `1`. In the `Graded K L X I` vocabulary of
`Pressure/Sector/Defs.lean`, the atom index is used as the **label leg** `L` (the first index of
`coeff`), and the two sides are separated by the two degree axes `X = Unit` and `I = Unit`:

```text
baseDeg = (Finsupp.single () 1, 0) : Deg Unit Unit,
dirDeg  = (0, Finsupp.single () 1) : Deg Unit Unit.
```

The explicit array `literalCharArray U N : Graded ℂ (CharAtomIdx N) Unit Unit` is defined by

```text
label := ⊥,
row   := fun _ => 0,
tap   := fun _ => 0,
score := 0,
coeff l d :=
  if d = baseDeg then bridgeA U N l
  else if d = dirDeg then bridgeB N l
  else 0.
```

Here `bridgeA U N` and `bridgeB N` are exactly the MA10 functions (`ma10_bridge.lean`):
`bridgeA U N (some χ) = D_χ`, `bridgeA U N none = 1`, `bridgeB N (some χ) = conj(P_χ)`,
and `bridgeB N none = 0`. Thus `coeff(χ, baseDeg) = D_χ`, `coeff(1, baseDeg) = 1`,
`coeff(χ, dirDeg) = conj(P_χ)`, and `coeff(1, dirDeg) = 0`.

## 2. Kernel-checked support statements

The declarations in `ma20_literal_encoding.lean` prove:

* `literalCharArray_base` and `literalCharArray_dir`: the two nonzero degree values of
  `coeff` are exactly `bridgeA U N l` and `bridgeB N l`;
* `literalCharArray_support_iff`: for every label `l` and degree `d`,

  ```text
  coeff l d ≠ 0 ↔
    (d = baseDeg ∧ bridgeA U N l ≠ 0) ∨
    (d = dirDeg  ∧ bridgeB N l ≠ 0);
  ```

* `literalCharArray_sector_iff`: for a sector `z : (Fin n → CharAtomIdx N) × Word n d`,

  ```text
  sector n d z ≠ 0 ↔
    ∀ i, (z.2 i = baseDeg ∧ bridgeA U N (z.1 i) ≠ 0) ∨
         (z.2 i = dirDeg  ∧ bridgeB N (z.1 i) ≠ 0);
  ```

* `literalCharArray_sector_apply`: the sector value is the explicit product of the selected
  `bridgeA`/`bridgeB` entries;
* `literalCharArray_sector_degree_sum`: every nonzero sector has
  `d.1 () + d.2 () = n`, i.e. the row degree counts the base-side copies and the tap degree
  counts the direction-side copies.

## 3. Scope and what remains

This closes the **bare encoding and sector-support** deliverable of Item 159: because `Graded`
allows arbitrary `coeff : L → Deg X I → K` and arbitrary additive `score`, there is no
encoding obstruction from integrality, house bounds, or transcendental coordinates. The present
choice has trivial placements (`row = tap = 0`), trivial label view `⊥`, and zero score; it is
the minimal explicit encoding, not a pressure calculation.

Still open at the time of MA20.1:

* **`pressure-absolute-value` (Item 160):** choose the actual `v : AbsoluteValue ℂ ℝ` and the
  resulting score/budget form — **closed in MA20.2**;
* **`pressure-literal-rate` (Item 161):** compute the sector cost, rate, and pressure for the
  chosen pricing and score using the discharged `Laws` — **closed in MA20.3**;
* **`pressure-final-assembly` (Item 162):** connect a pressure bound to `rawTypeII N = o(N)`
  through the exact MA10 bridge and the `R_N` decomposition.

No ATG Condition 1, house, integrality, Type-II estimate, or pressure-bound claim is made by
MA20.1.

---

# MA20.2 — Item 160: the absolute value is `trivAV ℂ`, and the resulting score/budget form

**Milestone type:** Lean formalization of the absolute-value choice and of the score/budget form it
induces, for `pressure-absolute-value` (Item 160). The file `ma20_literal_valuation.lean`
(namespace `B1B1Port.MA20`, Lean 4.36.0 with the pinned Mathlib and the existing `Pressure/Sector`
library, zero `sorry`, axioms only the usual `propext`, `Classical.choice`, `Quot.sound`) is checked
with `lake env lean`. No concrete price, no pressure bound, no rate estimate, and no Type-II
conclusion is claimed.

**Verification.** The two MA20 modules are not `ATG` library roots, and `lake build` cannot build
them because both the `Transcendence` and the `ERH` library glob `OAI.+`, so Lake resolves
`OAI.NumberTheory.ExtendedRiemannHypothesis.*` to the wrong source tree. The reproducible check is

```text
lake env lean -o .lake/build/lib/lean/ma20_literal_encoding.olean ma20_literal_encoding.lean
lake env lean ma20_literal_valuation.lean
```

both exiting 0 with empty output.

## 1. Correction of the premise: only nonarchimedean `v` is admissible

MA20 §2 and the Item 160 node summary said the sector "supports both cases". That is wrong.
`FlexPrice` carries `ultra : IsNonarchimedean v` as a **field** (`Price/Defs.lean:39`), `Price`
extends `FlexPrice` (`:54`), and `PlanePrice v = Price Flat.width v` (`:68`). A `PlanePrice v`
therefore exists only for nonarchimedean `v`; the complex modulus — and any archimedean absolute
value — admits none. The envelope construction does not change this: `Price/Envelope/Cost.lean:80,97`
still takes `hv : IsNonarchimedean v`.

## 2. The choice

`literalAV : AbsoluteValue ℂ ℝ := trivAV ℂ` (`Price/Defs.lean:71`). The coefficients `D_χ` and
`conj P_χ` are transcendental complex numbers — their coordinates contain `Λ(r) = log p` — so no
nontrivial nonarchimedean absolute value on `ℂ` carries their arithmetic content, and the standard
complex absolute value is archimedean. `trivAV ℂ` is also the valuation of the library's own cold
price, `ColdPrice K extends Price Flat.width (trivAV K)` (`Price/Defs.lean:74`);
`coldPrice_pricing_v` records `(P.pricing).v = literalAV` for `ColdPrice.pricing`
(`Pressure/Bose/Pricing.lean:29`).

## 3. The resulting score/budget form

* `literalAV_isNonarchimedean`, `literalAV_eq_one_of_ne_zero`, `literalAV_log_eq_zero_of_ne_zero`:
  every nonzero multiplier has absolute value `1`, so the valuation term `Real.log (v u)` of the
  diagonal law is `0`.
* `diagonal_budget_of_literalAV`: the diagonal budget hypothesis reduces to the pure score
  inequality `b.score e ≤ a.score d + η`.
* `kernel_multiplier_literalAV`: the kernel multiplier bound `v (φ x) ≤ 1` holds for every semiring
  hom `φ`, so no p-adic integrality input is needed and the Dwork/Artin–Hasse machinery is not used.
* `val_smul_literalAV`, `cost_smul_literalAV`: scaling by a nonzero scalar is free.
* `cost_scaleCoeff_literalAV`, `rate_scaleCoeff_literalAV`, `pressure_scaleCoeff_literalAV`:
  uniformly scaling the coefficients of a graded array leaves every sector cost, every rate, and the
  pressure unchanged. The price sees placement only, never coefficient magnitude — which is why the
  transcendental `log p` coordinates cost nothing.
* `pressure_diagonal_literalAV`, `pressure_diagonal_literalAV_zero_score`,
  `pressure_kernel_literalAV`: the discharged sector calculus (`Pressure/Sector/Proof.lean:19,37`)
  instantiated at `PlanePrice literalAV`, with the valuation and integrality hypotheses discharged.

## 4. The Item 159 literal character array

* `literalCharArray_score_eq_zero`: the array carries score `0`.
* `literalCharArray_rate_eq`: with `literalAV` and that zero score, the sector rate is the bare
  price per copy, `rate = cost/n`.
* `literalCharArray_cost_scaleCoeff`: scaling the array's coefficients is free.
* `literalCharArray_diagonal_free`: any zero-score diagonal image of the array has pressure at most
  that of the array itself — under `literalAV` the diagonal transform pays nothing.

## 5. Scope and what remains

This closes Item 160: the choice is made, the premise of the node is corrected, and the resulting
score/budget form is kernel-checked. The consequence for the route is that with `v = trivAV ℂ` the
valuation budget contributes **nothing** (`Real.log (v u) = 0` identically), so any budget must come
from the additive score and from the cold price's placement cost.

Not claimed, and left to the remaining nodes:

* no concrete price `p : PlanePrice literalAV` is constructed — the library builds `ColdPrice ℂ`
  only under hypotheses (`Price/HeightProfile.lean:120,182`);
* **`pressure-literal-rate` (Item 161):** the sector cost, rate, and pressure of the literal
  encoding for a chosen price and score — **closed in MA20.3**;
* **`pressure-final-assembly` (Item 162):** the connection to `rawTypeII N = o(N)` through the exact
  MA10 bridge and the `R_N` decomposition.

No ATG Condition 1, house, integrality, Type-II estimate, or pressure-bound claim is made by
MA20.2.

---

# MA20.3 — Item 161: the sector rate and pressure of the literal encoding are exactly `0`

**Milestone type:** Lean formalization of the sector rate and pressure of the literal character
array, for `pressure-literal-rate` (Item 161). The file `ma20_literal_rate.lean` (namespace
`B1B1Port.MA20`, Lean 4.36.0 with the pinned Mathlib and the existing `Pressure/Sector` library,
zero `sorry`, axioms only the usual `propext`, `Classical.choice`, `Quot.sound`) is checked with
`lake env lean`. No concrete price and no Type-II conclusion is claimed.

**Verification.** As in MA20.2, these modules are not `ATG` library roots and `lake build` cannot
build them (the `Transcendence` and `ERH` libraries both glob `OAI.+`). The reproducible check is

```text
lake env lean -o .lake/build/lib/lean/ma20_literal_encoding.olean ma20_literal_encoding.lean
lake env lean -o .lake/build/lib/lean/ma20_literal_valuation.olean ma20_literal_valuation.lean
lake env lean ma20_literal_rate.lean
```

all exiting 0 with empty output.

## 1. Verdict

The calculus does **not** fail here. For the Item 159 literal character array (`label = ⊥`,
`row = tap = 0`, `score = 0`) and **every** price `p : PlanePrice literalAV` of the Item 160
valuation, every nonzero sector has cost `0` and rate `0`, and the pressure is exactly `0`. That is
an explicit pressure value, not merely a bound.

## 2. How the value is obtained

* `unitSource N : Graded ℂ (CharAtomIdx N) Empty Empty` — a degree-free source with all coefficients
  `1`.
* `pressure_literalCharArray_le_unitSource`: the discharged `Laws.kernel_copy`
  (`Pressure/Sector/Proof.lean`) with `φ = id`, `R = ℂ`, `f = id`, `B = ⊥`, `g = id`, `s = 0` and
  `η = 0`. Under `literalAV` the integrality hypothesis is automatic (Item 160), the kernel is pure
  because all data is visible at the origin, and the score comparison is trivial, so

  ```text
  (literalCharArray U N).pressure p ≤ (unitSource N).pressure p.
  ```

* `pressure_unitSource_eq`: `Laws.finite` reduces the degree-free source to the price of the
  all-ones label tensor, and `Price.cost_atom` evaluates it — with `literalAV` a nonzero entry has
  value `1`, so the price is `logBot 1 = 0` and the source pressure is `0`.
* `literalCharArray_pressure_le_zero`: the literal array has pressure at most `0`.
* `literalCharArray_rate_eq_zero`, `literalCharArray_cost_eq_zero`: `Price.cost_nonneg` gives
  `0 ≤ cost` on every nonzero sector, and `Graded.cost_eq` writes `cost = n · rate − score`; with
  the zero score and `rate ≤ 0` this forces `rate = 0` and `cost = 0`.
* `literalCharArray_pressure_eq_zero`: the one-copy sector at the unit label and `baseDeg` is
  nonzero, so `0 ≤ pressure` as well.

## 3. The boundary: `0` is the floor

`rate_nonneg_of_score_zero` records the general fact behind the value: under `literalAV` every
nonzero tensor has nonnegative price (`Price.cost_nonneg`), so a zero-score array can never have a
negative rate. The bare encoding therefore sits exactly at the borderline — the calculus gives no
strict contraction, and none is available from this valuation with a zero score. A strict gain
(`pressure < 0`, or an `η > 0` slack in `Transform.pressure`) requires a nonzero — negative — score,
or a nontrivial absolute value; that is the content the assembly still has to supply.

## 4. Scope and what remains

Closed: the rate and pressure of the Item 159 encoding under the Item 160 valuation, for every price
with that valuation, together with the boundary statement of §3.

Not claimed:

* no concrete price `p : PlanePrice literalAV` is constructed;
* no nontrivial score or placement is chosen — the array keeps the Item 159 trivial placements, so
  this is the pressure of the **bare** encoding;
* **`pressure-final-assembly` (Item 162):** the connection to `rawTypeII N = o(N)` through the exact
  MA10 bridge, which needs a strictly contracting encoding.

No ATG Condition 1, house, integrality, Type-II estimate, or pressure-bound claim beyond the exact
value above is made by MA20.3.

> **Status update (MA21.2):** the last sentence of §3 — "requires a nonzero — negative — score, or a
> nontrivial absolute value" — is corrected there: `ma21_floor.lean` proves that the bare array has
> `pressure ≥ 0` for **every** absolute value and every price over it, so the absolute value alone
> cannot produce a strict contraction on this encoding. The exact value `0` of §1 is unchanged.

---

# MA21 — Item 162, partial: the non-unit error on paper, an arithmetic separation family, and a transport obstruction to a Galois-invariant magnitude bridge

**Milestone type:** paper proof, `ma21_sector_obstruction.tex` / `ma21_sector_obstruction.pdf` (8 pages),
written against `PROBLEM-162.md` and audited here line by line plus numeric spot-checks. **No Lean
declaration is added, and the paper claims no local Lean verification.** No Type-II estimate is claimed.
No production module, trusted import list or platform catalogue was changed.

## 1. Verdict

The paper is correct in everything it claims, with one external input made explicit and four
imprecisions that change no conclusion (§4). For Item 162 it delivers:

1. **Sub-problem A on paper, with explicit constants.** For every prime-weight family
   `0 < w_p ≤ log p`, every integral cutoff `U ≥ 0` and every `N ≥ 2`,
   `|R_w(N)| ≤ √(N/3)·(log N)²` and `|R_w(N)| = O_η(N^η)` with a displayed constant. At `w = log`
   this is `|nonUnitTypeII N| = o(N)`, the piece Problem 162 needs in order to pass from `T^×` to
   `rawTypeII`.
2. **An arithmetic separation family (unconditional).** There is a single family
   `w_p = c_p·log p`, `c_p ∈ ℚ ∩ [1/2,1]`, `c_p → 1`, with
   `Σ_{k≤x}|Λ(k) − Λ_w(k)| ≤ 2x/log x` for all `x ≥ 2`, such that
   `min{|T_w(N)|, |B_w(N)|} ≥ 2^{-32}·N` for infinitely many even `N`. The same construction gives an
   unconditional lower bound for the *absolute* unit-restricted sum with the **original** weights
   (inequality (7) below).
3. **A restricted impossibility theorem (9), conditional on (L).** Under algebraic independence of
   the prime logarithms over `ℚ̄`, one field automorphism carries the original coefficients to the new
   ones and transports every price, so all sector costs and pressures agree. Consequently no predicate
   on the weight class that is invariant under that transport can imply `|T_u(N)| = o(N)` or
   `|B_u(N)| = o(N)` for all `u` in the class.

This is a partial result toward the S3 reading of Problem 162. S1, S2 and unrestricted S3 remain open:
the estimate for the von Mangoldt function itself is not proved, and arguments that use
`exp(ℓ_p) = p`, rational approximations to logarithms, an embedding-tied price, or score bounds
depending on the real summands are outside the obstruction.

## 2. What is proved

Notation (paper, page 1): for positive prime weights `w_p`, `Λ_w(p^k) = w_p` and `Λ_w = 0` elsewhere,
`a_U(m) = Σ_{d|m, d>U} μ(d)`, and

```text
B_w(N) = Σ_{m,n>U, 2mn<N} a_U(m)·Λ_w(n)·Λ_w(N−mn) = T_w(N) + R_w(N),
```

where `T_w` restricts to `(N−mn, N) = 1`. For `w_p = log p` these are `rawTypeII`, `unitTypeII`
(`T^×`) and `nonUnitTypeII` (`R_N`).

### 2.1 The non-unit error

```latex
|R_w(N)| \le \sqrt{N/3}\,(\log N)^2,
\qquad
|R_w(N)| \le \frac{8\,C_{\eta/2}}{2^{\eta/2}e^2\eta^2}\,N^\eta,
\qquad
C_b=\prod_{q<2^{1/b}} 2q^{-b},
```

hence `|R_w(N)| ≤ εN` for `N ≥ max{2, (64/(√3 e² ε))^4}`. The proof: a contributing reflection
`s = N − mn` is a prime power `p^j` with `p | N` and `N/2 < s < N`, so each `p | N` occurs at most
once; with `k = N − s` the inner sum is bounded by `(2^{ω(k)}/2)·log k` (pairing the squarefree
divisors of `m` by a fixed prime), and `2^{ω(k)} ≤ C_b k^b`.

### 2.2 The separation family and the absolute lower bound

Pages 3–5 are elementary. With `X = X_j = 2^{5·2^{j+15}}`, `D = X^{1/5}`, `Y = D^{1/32}`, the dyadic
Chebyshev bound `θ(y) − θ(y/2) ≥ y/16` (`y ≥ 2^{20}`) and the squarefree-product estimate
`(1/2) log u ≤ Π_{p≤u}(1+1/p) ≤ 16 log u` produce many squarefree `d ∈ (D/2, D]` with least prime
factor `> h`, hence many tuples `(d, h, n, r)` with `N = dhn + r`, `dhn ≤ X/2 < r`. For each such
tuple `a_U(dh) = −μ(d)` and `n` is the only prime-power divisor of `N − r` above `U`, so the tuple
contributes `−μ(d)·log n·log r`; for the selected `N` at least half of these contributions have one
common sign. A pigeonhole over `N` and a stopping argument give a set `E_j` of primes `r ∈ (X, 2X]`
with

```latex
2^{-29}\,j\,N_j \;\le\; M_j=\sum_{r\in E_j}\log n_r\log r \;\le\; 2^{-28}\,j\,N_j ,
```

and, with the original weights and `F_U(k) = Σ_{mn=k, m,n>U} a_U(m) Λ(n)`,

```latex
\sum_{\substack{N_j/2<s<N_j\\(s,N_j)=1}} |F_U(N_j-s)|\,\Lambda(s)
\;\ge\; M_j \;\ge\; 2^{-29}\,j\,N_j \;\ge\; 2^{-34}\,N_j\log\log N_j .
```

Changing `c_r` to `1 − t` for `r ∈ E_j` with `t ∈ {0, 1/(4j), 1/(2j)}` moves `T_w(N_j)` and
`B_w(N_j)` by the same signed amount `±t·M_j`; one of the three choices keeps both moduli at least
`M_j/(8j) ≥ 2^{-32} N_j`. Later blocks do not touch `N_j`, and the total `L¹` loss is at most
`2x/log x`.

### 2.3 Transport of the sector calculation and the obstruction

Under (L) the field `F = ℚ̄(ℓ_p : p prime)` is a rational function field, so
`σ(ℓ_p) = c_p ℓ_p`, `σ|ℚ̄ = id` is an automorphism of `F`, extends to `ℂ`, commutes with conjugation
on `F`, and fixes all character values; the exact identity `Σ_χ χ(−1) D_χ conj P_χ = φ(N) T_w(N)` and
the split-power identities therefore transform exactly. For any admissible valuation `v` and price
`P`, `v^σ(z) = v(σ^{-1}z)` and `P^σ.val(L, T) = P.val(L, σ^{-1}∘T)` satisfy all
`FlexPrice`/`Price`/`ColdPrice` axioms (kernel integrality from `v^σ(σ z) = v(z)`; the trivial
valuation is fixed). With `a^σ` the array whose coefficients are transformed entrywise and all other
data fixed,

```text
cost_{P^σ}(a^σ, n, d) = cost_P(a, n, d),      pressure_{P^σ}(a^σ) = pressure_P(a).
```

For the sign-probed `h`-copy sector of the Item 159 array (total degree `(h−1, 1)`), whose entries sum
to `h(h−1)·φ(N)·T_u(N)`, the transported tensor differs entrywise by a multiplier read from the label
word alone, visible at the center, of trivial absolute value `1` together with its inverse; the kernel
inequality in both directions gives equality of the two costs at the **same** trivial-valuation price.

**Theorem (9).** Assume (L). Let `H` be any predicate on the class of weights `u` with
`1/2 ≤ u_p/ℓ_p ≤ 1`, `u_p/ℓ_p → 1` and `Σ_{k≤x}|Λ(k) − Λ_u(k)| ≤ 2x/log x`, invariant under the
transport above (including its auxiliary witnesses: prices, kernels, purity witnesses). If `H(ℓ)`
holds, then neither `∀u, H(u) ⟹ |T_u(N)| = o(N)` nor `∀u, H(u) ⟹ |B_u(N)| = o(N)` is true along the
even integers; one may take `ε = 2^{-33}`.

Page 8 adds two observations: the selected subsequence `T_ℓ(N_j)` (and `B_ℓ(N_j)`) is algebraically
independent over the field generated by `ℚ̄` and the unselected prime logs (triangular substitution in
`ℓ_{r_j}`), hence transcendental and nonzero — with no lower bound for the absolute values; and a score
example showing that scores can encode the answer (`pressure = |T_ℓ(N)|/N − ε` at zero cost), so that a
negative-pressure statement alone carries no arithmetic content.

## 3. Verification

Audited here, not by Lean:

* **Estimates (3), (4) and the counting step.** Re-derived from the binomial-coefficient and
  Euler-product arguments as written; numerically checked with zero violations for `y ≤ 3·10^6`
  (`θ(y) ≤ 2y log 2`, and `θ(y) − θ(y/2) ≥ y/16` for `y ≥ 2^{20}`), for `u ≤ 2·10^5`
  (`(1/2) log u ≤ S(u) ≤ 16 log u`) and for `k ≤ 2·10^5` (`2^{ω(k)} ≤ C_{1/2} k^{1/2}`).
* **Inequality (1) and the `R_w` bound.** Brute-force check: no violation of
  `|Σ_{mn=k, m,n>U} a_U(m) Λ_w(n)| ≤ (2^{ω(k)}/2) log k` for `k < 400`, `U ∈ {0,1,2,5}` (the bound is
  attained); no violation of `|R_w(N)| ≤ √(N/3)(log N)²` for `N < 160` and `U ∈ {0, ⌊N^{1/5}⌋}`
  (largest ratio `0.137`).
* **The construction.** `a_U(dh) = −μ(d)` under `P^-(d) > h` and `d ≤ U < dh`; the only factorization
  of `N_j − r` with both factors above `U` and a prime-power second factor is `(dh, n_r)` (checked in
  both the `n`-containing and `n`-free cases); the pigeonhole and stopping steps; the choice of `t`;
  and the `L¹` loss.
* **Weighted identities.** Brute-force check of `Σ_χ χ(−1) D_χ conj P_χ = φ(N) T_w(N)` and of the
  sign-probed sector sum `h(h−1) φ(N) T_w(N)` for `N ∈ {8,10,12,15,16,20,24}`, `U ∈ {0,1}`,
  `h ∈ {2,3}` and random rational weights `c_p ∈ {1/2, 3/4, 1}`: zero violations.
* **Transport.** Each price axiom under `P ↦ P^σ`, the sector/expansion commutation behind (8), the
  fixed-price multiplier argument, and the triangular independence argument.
* **The `N = p(p+q²)` family.** With `q ≤ U < q²` the monomial `ℓ_p ℓ_q` occurs in `R_ℓ(N)` exactly
  once, with coefficient `−1` (the pair `(m, n) = (p, q²)` at `s = p²`), so (L) makes `R_ℓ(N)`
  transcendental.
* **The PDF** matches the TeX (text extracted and compared).

## 4. Imprecisions found in the audit

None changes a conclusion.

1. **Page 2, the `log² N` step.** `Σ_{p|N} log p ≤ log N` gives `ω(N) ≤ log N / log 2`, not the
   `ω(N) ≤ log N` used in the displayed bound. The bound as stated is nevertheless true:
   `ω(N) ≤ log N` holds for every `N ≥ 7` (it fails only at `N = 2, 6`), and for `N ≤ 6` one checks
   directly that `R_w(N) = 0` except `R_w(6) = w_2²` at `U = 0`.
2. **Page 5, the increment bound.** "Each increment is at most `log² N_j`" should be
   `log X · log(2X)`; the inequality actually used, `≤ 2^{-29} N_j`, holds with an enormous margin
   because `N_j > X_1 = 2^{327680}`.
3. **Page 5, the attribution of (7) to "uniqueness".** (7) needs the stronger statement that the only
   contributing factorization of `N_j − r` is `(dh, n_r)`; it follows from the prime-power analysis of
   page 4 (both cases checked in §3), but it is more than the tuple-uniqueness proved there.
4. **Page 7, "before the probe".** The paragraph claims equal *sector costs* for arbitrary weights.
   The kernel it describes acts on the degree leg, so a target sector at a fixed total degree is a sum
   of kernel images of source sectors at all totals: what follows is equality of *pressures* (the
   `kernel` law in both directions) and of the unrestricted tensor costs, not sector-cost equality at
   fixed totals. The paragraph is not used by (9).

## 5. Scope and what remains

Closed on paper: sub-problem A of Problem 162 (`|nonUnitTypeII N| = o(N)`), and the restricted
transport obstruction (9) under (L). Still open: S1 (the estimate), S2 (a sharp conditional reduction),
unrestricted S3 (a no-go for the sector route as posed), and any argument that uses the arithmetic
input the obstruction excludes. The obstruction is conditional on the external input (L) — the
`openai/math` comparator target `algebraicIndependent_pi_primeLogs`, whose solution module is
`MixedTate.NumericalPeriods` — and pages 2–5 do not use it. Formalizing (A) is now a concrete Lean
target; (9) is not a Lean statement as written.

## 6. Files

* `ma21_sector_obstruction.tex`, `ma21_sector_obstruction.pdf` — the paper.
* `PROBLEM-162.md` — the self-contained statement of Item 162 that the paper answers.
* `/tmp/opencode/ma21_check.py` (scratch, not added to the repository) — the numeric spot-checks of
  §3.

---

# MA22 — Item 162, Problem B, partial S3: sparse rational changes of the prime weights defeat any magnitude bridge that is stable under them

**Milestone type:** paper proof, `Problem-B-S3.tex` / `Problem-B-S3.pdf` (5 pages), written against
`PROBLEM-B.md` and audited here line by line plus numeric spot-checks. **No Lean declaration is added
and the paper claims no local Lean verification.** No Type-II estimate is claimed. **Problem B is not
resolved.**

## 1. Verdict

The paper is correct in what it claims. It strengthens the MA21 separation to a sparse, arbitrarily
small perturbation, and it turns the resulting obstruction into an unconditional statement for a
larger class of predicates:

1. **Theorem 1 (unconditional).** For every `0 < η ≤ 1`, every cutoff `P ≥ 5`, arbitrary positive
   integers `M_p` and every prime set `S` with
   `#(S ∩ (X,2X]) ≥ X/(log X·√(log₃X))` for arbitrarily large `X`, there is a rational perturbation
   `u_p = c_p·log p`, `c_p ∈ [1/2,1]`, `c_p ≡ 1 (mod M_p)`, supported on `E ⊆ S ∩ (P,∞)`, with
   summable error `D(u) := Σ_{k≥2}|Λ_u(k) − Λ(k)|(log k)/k < η²` and
   `Σ_{k≤x}|Λ_u(k) − Λ(k)| ≤ η²·x/log x`, such that along infinitely many even `N`
   `min{|T_u(N)|, |B_u(N)|} > N·F(N)` for the unbounded function `F(x) = exp(√(log₄x))`, and the
   perturbation itself moves both sums by more than `N·F(N)`.
2. **Theorem 2 (unconditional).** For every predicate `H` on the class of MA21 §4.3 that is
   preserved under such sparse rational changes (with parameters `η, P, S, (M_p)` chosen for `H`),
   `H(λ)` true implies that `∀u, H(u) ⟹ T_u(N) = o(N)` and its `B_u` version are both false.
3. **Relation to MA21.** Under (L) the new class contains the transport-invariant class of MA21
   strictly: `D(u) < ∞` lies in the new class and is not transport-invariant.

It does **not** resolve Problem B. The estimate for the original weights is untouched, the paper
says so explicitly, and the obstruction is conditional on a stability hypothesis that is not
automatic. The node `pressure-final-assembly` stays `pending`.

## 2. What is proved

### 2.1 Theorem 1 — a sparse, arbitrarily small perturbation with unbounded normalized sums

With `F(x) = exp(√(log₄x))` for `x > exp(exp(e))` and `F(x) = 1` otherwise, and
`D(u) = Σ_{k≥2}|Λ_u(k) − Λ(k)|·(log k)/k`:

```latex
0\le 1-c_p\le \frac{\eta}{2F(p)},\qquad
\sum_{p\in E}\frac{F(p)(\log p)^2}{p}<\eta,\qquad
\mathcal D(u)<\eta^2,\qquad
\sum_{k\le x}\bigl|\Lambda_u(k)-\Lambda(k)\bigr|\le \eta^2\,\frac{x}{\log x}\quad(x\ge 2),
```

and, along infinitely many even `N`,

```latex
\min\{|T_u(N)|,\ |B_u(N)|\}>N\,F(N),\qquad
|T_u(N)-T_\lambda(N)|>N\,F(N),\qquad
|B_u(N)-B_\lambda(N)|>N\,F(N).
```

Proof structure (pages 2–4):

* **Primes in a short interval in a reduced class (5).** From the cited explicit prime-number-theorem
  bound in arithmetic progressions, with the constant weakened to `1/160`, one gets
  `#\{z < p ≤ 2z : p ≡ a (mod q)\} ≥ z/(2φ(q)·log 2z)` whenever `3φ(q) ≤ 80 log z`.
* **The modulus.** `Q = Π_{p≤y} p` with `y = ⌊√(log log X)⌋`, so `Q ≤ log X`,
  `Q/φ(Q) ≥ log(y+1) ≥ (1/2)·log₃X`, and `Q` is even.
* **The factor set.** `r = 2t+1` exponent intervals of length `h = 1/(10t(t+1)r)` partition
  `(α, β]` with `α = 1/(5(t+1)) + 1/(20t(t+1))` and `β = 1/(5t) − 1/(20t(t+1))`; `M` is the set of
  products of one prime from each interval, and `Σ_{m∈M} 1/m ≥ (100t²)^{−r}`.
* **Many triples at one even target.** For `s ∈ S ∩ (X,2X]`, `m ∈ M` and primes
  `n ∈ (X/(4m), X/(2m)]` with `n ≡ −s·m^{-1} (mod Q)`, the number `N = s + mn` is an even multiple
  of `Q` in `(5X/4, 5X/2]` with `(s,N) = 1`. A pigeonhole over at most `3X/Q` targets gives one `N`
  carrying at least `X/L²` triples (`L = log X`).
* **The exact coefficient.** `X^{tβ} < X^{1/5} < N^{1/5} ≤ (3X)^{1/5} < X^{(t+1)α}`, so the divisors
  of `m` not exceeding `U` are exactly the products of at most `t` of its `2t+1` primes, whence
  ```latex
  a_U(m)=-\sum_{i=0}^{t}(-1)^i\binom{2t+1}{i}=(-1)^{t+1}\binom{2t}{t},
  \qquad \binom{2t}{t}\ge 2^t\ge W^4
  ```
  for `t = ⌈6 log W⌉`, `W = F(3X)`. Since `mn` is squarefree with `n` the only prime factor above
  `U`, each selected `s` occurs exactly once at this `N` and the only contributing inner argument is
  `n`; the coefficient of `u_s` is `(−1)^{t+1}·C(2t,t)·log n`, of one common sign.
* **Five choices with one spacing.** With `d_s ≡ 0 (mod M_s)` in `[η/(20W), η/(10W)]` and
  `c_s = 1 − b·d_s`, `b ∈ {1,…,5}`, each of `T_u(N)`, `B_u(N)`, `T_u(N) − T_λ(N)`,
  `B_u(N) − B_λ(N)` is an arithmetic progression in `b` whose spacing exceeds `2N·F(N)`; at most
  four choices are excluded. Later steps use only primes above the chosen `N` and preserve all four
  values.
* **The cost of the changes.** The per-step contribution to `Σ_{p∈E} F(p)(log p)²/p` is at most
  `4JWL²/X ≤ η·2^{−j}/2`; `D(u) < η²` follows from `Σ_{k≥1} k/p^k < 2/p`, and the uniform `L¹`
  bound from `k/log k ≤ x/log x` for `3 ≤ k ≤ x`.

### 2.2 Theorem 2 — the obstruction for predicates stable under sparse rational changes

Work on the class `A` of MA21 §4.3 (`1/2 ≤ u_p/log p ≤ 1`, `u_p/log p → 1`,
`Σ_{k≤x}|Λ_u(k) − Λ(k)| ≤ 2x/log x`). Let `H(u)` collect all premises of a proposed uniform
implication, with auxiliary witnesses quantified inside `H`. The class of predicates consists of
those `H` for which there exist `η, P, S, (M_p)` as in Theorem 1 such that `H(λ)` implies `H(u)` for
every `u ∈ A` obtained from `λ` by rational changes satisfying (2), supported on `S ∩ (P,∞)` and
satisfying `c_p ≡ 1 (mod M_p)`.

> **Theorem 2.** For any predicate in this class with `H(λ)` true, both
> `∀u ∈ A, H(u) ⟹ T_u(N) = o(N)` and `∀u ∈ A, H(u) ⟹ B_u(N) = o(N)` are false along the even
> integers; the threshold in `N` may depend on `u`.

The proof applies Theorem 1 to the parameters of `H`; no price, no existence assertion for prices
and no transcendence hypothesis enters this step.

### 2.3 What fixed data can be retained

The cutoff `P` retains any finite list of prime weights. The congruences retain, at each prime `p`,
any finite list of fixed nonarchimedean absolute values `v` on `ℂ` with `v(q) < 1` for some rational
prime `q`: including a large power `q^k` in `M_p` makes `v(u_p − log p) < ε_{p,v}` without
transporting those absolute values. The paper explicitly does **not** assert invariance of an entire
fixed price. Under (L), rescaling the independent generators by nonzero rationals is invertible, so
the transport theorem of MA21 §4.2 puts every transport-invariant predicate of MA21 into the new
class; the inclusion is strict, since `D(u) < ∞` is in the new class but the family
`c_p = 1 − 1/(100⌈(log p)²⌉)` lies in `A` and has `D(u) = ∞`.

## 3. Verification

Audited here, not by Lean:

* **The prime estimate and the counting chain (5)–(9):** the reduction of the cited bound to the
  interval count, the choice of `Q` and the estimate `Q/φ(Q) ≥ log(y+1) ≥ R/2`, the reciprocal mass
  `(100t²)^{−r}`, the triple count `X²/(8φ(Q)L²√R(100t²)^r)` and the pigeonhole with at most `3X/Q`
  targets, including the requirement `√R ≥ 48(100t²)^r` (consistent with `t ≈ 6√(log R)` and
  `r·log(100t²) = o(log R)`).
* **The coefficient identity and the divisor threshold:** `a_U(m) = (−1)^{t+1}C(2t,t)` under
  `X^{tβ} < X^{1/5} < N^{1/5} ≤ (3X)^{1/5} < X^{(t+1)α}`, and `C(2t,t) ≥ 2^t ≥ W^4`.
* **Uniqueness:** `mn` is squarefree with `n` the only prime factor above `U`, so no other pair
  `(m', n')` with both factors above `U` and a prime-power second factor contributes at `N − s`;
  the selected primes cannot occur on the inner leg (`s > N/2`) or through a higher power
  (`s² > N`).
* **The five-choice step and the cost estimates:** the common sign of all constructed terms, the
  spacing `K·Σ_s d_s (log s)(log n_s) ≥ η²2^{−j}XW²/960 > 6XW > 2N·F(N)`, the exclusion count, the
  per-step cost `≤ η2^{−j}/2`, the bound `D(u) < η²`, and the uniform `L¹` bound.
* **Theorem 2 and the strict-inclusion example.**
* **Numeric spot-checks** (`/tmp/opencode`, scratch): the alternating-binomial identity for
  `t < 40`; `C(2t,t) ≥ 2^t` and `≥ W^4` for `t = ⌈6 log W⌉`; monotonicity of `k/log k` for
  `k ≥ 3`; the strict-inclusion family against `x/(5 log x)` (worst ratio `0.085`) and the growth of
  its `D(u)` partial sums.
* **The PDF** matches the TeX (text extracted and compared).

## 4. Imprecisions found in the audit

None changes a conclusion.

1. **Page 4, "all `u_n` still equal `log n`".** The stated reason, `n > X^{1/3}`, does not by itself
   exclude the primes changed at earlier steps (`s' ≤ 2X_i < 8X^{1/3}/5`). The conclusion follows
   from the stronger bound already available in the setup, `n > z = X/(4m) ≥ √X/4`.
2. **Page 4, "no selected prime can occur on the inner leg since `s > N/2`".** This also uses
   `U ≥ 2`, which holds for the constructed `N`.
3. **The cited prime bound.** The constants and the range `x₀(q)` are quoted from Bennett–Martin–
   O'Bryant–Rechnitzer, Theorem 1.2, and were not checked against that paper. The statement actually
   used — a lower bound for primes in `(z,2z]` in a reduced class for `q ≤ 3 log z` — is a standard
   consequence of explicit prime-number-theorem bounds in arithmetic progressions for small moduli.

## 5. Scope: why Problem B is still open

* The obstruction is conditional on the **stability** of `H` under the sparse rational changes of
  Theorem 1. That stability is a hypothesis on the proposed argument, not an automatic property.
* Arguments that use `e^{u_p} = p` at every prime, a price that is not stable under such changes, or
  other arithmetic input remain outside the obstruction.
* Theorems 1 and 2 are unconditional; (L) is used only to compare the new class with the
  transport-invariant class of MA21.
* The estimate for the original weights `λ` is untouched. Problem B — `|T^×(N)| = o(N)` along even
  `N` — remains open, so `pressure-final-assembly` stays `pending`; the difficulty estimate is
  unchanged, since the obstructions narrow the admissible arguments rather than reducing the
  remaining work.

## 6. Files

* `Problem-B-S3.tex`, `Problem-B-S3.pdf` — the paper.
* `PROBLEM-B.md` — the self-contained statement of Problem B that the paper answers.
* `ma21_sector_obstruction.tex`, `ma21_sector_obstruction.pdf` — the obstruction this one extends.

---

# MA21.1 — Item 162, sub-problem A: `|nonUnitTypeII N| = o(N)`, kernel-checked

**Milestone type:** Lean formalization of sub-problem A of Item 162 (`pressure-final-assembly`),
the deliverable that `ATG.md` MA21 §5 named as "now a concrete Lean target". The file
`ma21_nonunit_error.lean` (namespace `B1B1Port.MA21`, Lean 4.36.0 with the pinned Mathlib, zero
`sorry`, zero `admit`, no `native_decide`, no new `axiom`/`opaque`, axioms only the usual
`propext`, `Classical.choice`, `Quot.sound`) is checked with `lake env lean ma21_nonunit_error.lean`.
**Item 162 is not resolved**: no Type-II estimate is claimed, and no statement about prices or the
sector calculus is made.

## 1. Verdict

Sub-problem A is now kernel-checked, in the von Mangoldt case and for an arbitrary cutoff:

```text
|nonUnitTypeIIAt U N| ≤ (2 / log 2) · √N · (log N)³        for every U and every N ≥ 2
```

hence `|nonUnitTypeII N| = o(N)` with the explicit threshold
`N₀ = max 2 ⌈(3456 / (log 2 · ε))⁴⌉`, and — through the MA10 decomposition
`rawTypeII N = unitTypeII N + nonUnitTypeII N` — the open estimate `RawTypeIILittleO` is
**equivalent** to the unit-restricted estimate `|unitTypeII N| = o(N)`. After this milestone the
whole content of Item 162 is Problem B.

## 2. What is proved

| declaration | content |
|---|---|
| `card_divisors_le_two_sqrt` | `#n.divisors ≤ 2·√n` (divisors above `⌊√n⌋` inject into those below it through `d ↦ n / d`) |
| `abs_truncatedMoebius_le_two_sqrt` | `\|a_U(m)\| ≤ 2·√m` |
| `card_nonUnitReflections_le` | the number of contributing reflections `s` — `N/2 < s < N`, `¬(s,N) = 1`, `Λ(s) ≠ 0` — is at most `log N / log 2` |
| `fiber_sum_le` | for each such `s`, `Σ_{N − mn = s} \|a_U(m)\|·Λ(n)·Λ(s) ≤ Λ(s)·2·√(N − s)·log(N − s)` |
| `abs_nonUnitTypeIIAt_le` | `\|nonUnitTypeIIAt U N\| ≤ (2/log 2)·√N·(log N)³`, every `U`, every `N ≥ 2` |
| `abs_nonUnitTypeII_le_of_ge` | `\|nonUnitTypeII N\| ≤ ε·N` for `N ≥ max 2 ⌈(3456/(log 2·ε))⁴⌉` |
| `nonUnitTypeII_littleO` | `∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, \|nonUnitTypeII N\| ≤ ε·N` — no parity assumption |
| `rawTypeII_littleO_iff_unitTypeII_littleO` | `RawTypeIILittleO ↔ UnitTypeIILittleO` |

The proof follows page 2 of `ma21_sector_obstruction.tex`:

* a contributing reflection `s = N − mn` is a prime power `p^k` with `p ∣ N` and `N/2 < s < N`
  (`prime_dvd_of_mem_nonUnitReflections`), and two distinct powers of one prime differ by a factor
  of at least `2`, so each prime divisor of `N` occurs at most once — the contributing reflections
  inject into `N.primeFactors`, and `2^{ω(N)} ≤ N` gives `ω(N) ≤ log N / log 2`;
* for each such `s` the pairs are regrouped by `N − mn = s`
  (`Finset.sum_fiberwise_of_maps_to`); on the fibre `n ↦ n` is injective into the divisors of
  `N − s`, `Σ_{d ∣ k} Λ(d) = log k`, and `|a_U(m)| ≤ 2√m ≤ 2√(N − s)`;
* `√N·(log N)³ = o(N)` through `log x ≤ 12·x^{1/12}`.

## 3. Relation to the paper

The paper proves the same statement for every prime-weight family `0 < w_p ≤ log p` and obtains
the sharper `|R_w(N)| ≤ √(N/3)·(log N)²` and `|R_w(N)| = O_η(N^η)` with displayed constants, using
the sign-splitting bound `|a_U(m)| ≤ 2^{ω(m)−1}` for `m > 1` and `2^{ω(k)} ≤ C_b·k^b` with
`C_{1/2} = 4/√6`. The formalization replaces the first by `#m.divisors ≤ 2√m` and the second by
the divisor count itself; this costs one factor of `log N` (the reflection count is bounded by
`log N / log 2` instead of `log N`) and the constant `2/log 2` instead of `1/√3`. Both bounds are
`o(N)`, and only the von Mangoldt case — the one sub-problem A asks for — is formalized.

## 4. Verification

```text
cd ~/github.com/fuck-tencent/goldbach-atg
lake env lean ma21_nonunit_error.lean     # exit 0; only the eight `#print axioms` lines
```

`ma21_nonunit_error.lean` imports only `Mathlib` and `ma10_bridge` (already built as a lake
artifact), so no `.olean` has to be rebuilt for it. `#print axioms` on all eight exported
declarations gives `[propext, Classical.choice, Quot.sound]`.

## 5. Scope and what remains

Closed, kernel-checked: sub-problem A, and the reduction of the open estimate to the unit-restricted
one. Still open, unchanged by this milestone: S1 (the estimate), S2 (a sharp conditional reduction)
and unrestricted S3 of `PROBLEM-162.md` §0, and with them the two framework pieces (C) a strictly
contracting comparison and (M) the magnitude bridge. The reduction also sharpens the M276 warning:
after this file, no "gain + bridge + budget" interface can be discharged by the non-unit half —
the remaining obligation is exactly `|T^×(N)| = o(N)`.

## 6. Files

* `ma21_nonunit_error.lean` — the formalization.
* `PROBLEM-162.md` — the statement of Item 162 this answers in part.
* `ma21_sector_obstruction.tex` / `.pdf` — the paper whose page 2 it formalizes.

---

# MA21.2 — Item 162: the Item 161 floor holds for every price and every absolute value, kernel-checked

**Milestone type:** Lean formalization of the boundary fact `PROBLEM-162.md` §3.4 (2), which the
repository previously only derived by hand. The file `ma21_floor.lean` (namespace `B1B1Port.MA21`,
Lean 4.36.0 with the pinned Mathlib and the existing `Pressure/Sector` library, zero `sorry`, axioms
only the usual `propext`, `Classical.choice`, `Quot.sound`) is checked with
`lake env lean ma21_floor.lean`. No Type-II estimate is claimed.

## 1. What is proved

* **`pressure_nonneg_of_coeff_eq_one`** (general form): let `a : Graded ℂ L X I` have
  `a.score d = 0` and `a.coeff l d = 1` for some label `l` and degree `d`. Then for **every**
  absolute value `v` on `ℂ` and **every** `p : PlanePrice v`, `(0 : EReal) ≤ a.pressure p`.
  The one-copy sector at `(l, d)` has value `1`; `Price.entry_le_cost` bounds its cost below by
  `logBot (v 1) = 0`, and with zero score `Graded.le_pressure` turns this into `0 ≤ pressure`.
* **`literalCharArray_pressure_nonneg`**: the bare Item 159 encoding has nonnegative pressure for
  every `v` and every `p : PlanePrice v` — the unit coordinate `bridgeA U N none = 1` pins the
  one-copy sector at `baseDeg`.
* **`not_literalCharArray_pressure_neg`**: consequently the Item 159 encoding never has strictly
  contracting pressure, whatever the absolute value and the price.

## 2. Consequence for the route

This closes `PROBLEM-162.md` §3.4 (2) and corrects the parenthetical "or a nontrivial absolute
value" in `ATG.md` MA20.3 §3 and in the `ATG.json` summary of Item 161: on the bare array a strict
contraction `pressure < 0` cannot be produced by the absolute value alone — for **every** `v` the
pressure is at least `0`. A strict contraction on an encoding that keeps the unit coordinate with
value `1` requires a negative score, or a different encoding. As in Items 160–161 the statements
quantify over `p : PlanePrice v` and no such price is constructed in the repository, so they are
conditional on its existence.

## 3. Verification

```text
cd ~/github.com/fuck-tencent/goldbach-atg
lake env lean -o .lake/build/lib/lean/ma20_literal_encoding.olean  ma20_literal_encoding.lean
lake env lean ma21_floor.lean     # exit 0; only the three `#print axioms` lines
```

`ma21_floor.lean` imports `Mathlib`, `ma10_bridge`, `ma20_literal_encoding` (the Item 159 array),
`Price.View.API` (`entry_le_cost`) and `Pressure.Sector.Rate` (`le_pressure`); the Items 160–161
modules are not needed.

## 4. Files

* `ma21_floor.lean` — the formalization.
* `ma20_literal_encoding.lean` — Item 159, whose array it instantiates.

---

# MA23 — Item 164: the full signed correlation as a sector quantity, kernel-checked

**Milestone type:** Lean formalization of the encoding piece (E) of `pressure-final-assembly`
(Item 162), i.e. the node `pressure-correlation-encoding` (Item 164). The file
`ma23_corr_encoding.lean` (namespace `B1B1Port.MA23`, Lean 4.36.0 with the pinned Mathlib and the
existing `Pressure/Sector` library, zero `sorry`, zero `admit`, no `native_decide`, no new
`axiom`/`opaque`, axioms only the usual `propext`, `Classical.choice`, `Quot.sound`) is checked with
`lake env lean ma23_corr_encoding.lean`. **Item 162 is not resolved**: no Type-II estimate is claimed,
no strictly contracting comparison (Item 165) and no magnitude bridge (Item 166) is supplied.

## 1. Verdict

Item 164 asked for a graded array — or a transform between graded arrays — whose sector values,
rates or pressure are (or bound) the signed correlation `Σ_χ χ(−1)·D_χ·conj P_χ = φ(N)·T^×(N)`,
equivalently the `n`-copy split-power form
`splitDot (signProbe (charSign N) n) 1 (bridgeA U N) (bridgeB N) = n(n−1)·φ(N)·T^×(N)`, in a form to
which the discharged Laws apply, and for a record of whether the chosen encoding is scalable. All
three are delivered and kernel-checked, for every `N > 1` (hence for every even `N`) and every `n`:

* the `n`-copy split-power form **is** a signed sector sum of the Item 159 array
  (`sectorSum_literalCharArray`);
* the correlation **is** a single sector value of an explicit array obtained from the Item 159 legs
  by the discharged `Transform` behind `Laws.kernel_copy` (`corrArray_sector`, `corrTransform`,
  `pressure_corrArray_le`);
* the encoding is scalable, so the scale-invariance no-go recorded for Item 167 applies to it
  verbatim (`corrArrayOf_scaleCoeff`, `corrArray_scalable`).

A structural fact falls out on the way: under the Item 160 valuation **every** zero-score array with
trivial label view and origin placements has pressure exactly `0` (or `⊥` for the zero array),
whatever the encoding (`pressure_literalAV_eq`). The `0` of Item 161 is therefore not a property of
the bare encoding but of the trivial valuation, and the pressure of every encoding in this file is
exactly `0`.

## 2. What is proved

| declaration | content |
|---|---|
| **Part 0 — the trivial-valuation floor, in general** | |
| `cost_eq_zero_literalAV` | for an array with `label = ⊥`, `row = tap = 0` and a nonzero sector, `a.cost p n d = 0` for every `p : PlanePrice literalAV`: `Price.entry_le_cost` bounds it below by `logBot (v entry) = 0`, and the atom view at the origin bounds it above by the same number |
| `rate_eq_zero_literalAV`, `pressure_eq_zero_literalAV` | with `score = 0`: every nonzero sector has rate `0`, and the pressure is `0` as soon as one sector is nonzero |
| `pressure_literalAV_eq` | `a.pressure p = 0 ↔ a.coeff ≠ 0` for every zero-score array of that shape and every `p : PlanePrice literalAV` |
| **Part 1 — the `n`-copy split-power form as a signed sector sum** | |
| `word_sum_twoDeg` | for `c l d = A l` at `baseDeg`, `B l` at `dirDeg`, `0` elsewhere: `Σ_{w : Word n ((n−1)·baseDeg + dirDeg)} ∏_k c (i k) (w k) = splitPower n 1 A B i` — the words with nonzero product are exactly the `n` words with one `dirDeg` |
| `sectorSum_twoDegArray` | `sectorSum (twoDegArray A B) w (splitDeg n) = splitDot w 1 A B` for every integer weight `w` on label tuples: **the split-power pairing is a sector sum** |
| `sectorSum_literalCharArray` | for the Item 159 array and the MA10 sign probe, `sectorSum (literalCharArray U N) (signProbe (charSign N) n) (splitDeg n) = n(n−1)·φ(N)·T^×(N)` |
| `literalCharArray_rate_splitDeg` | every nonzero `n`-copy sector at `splitDeg n` has rate `0` (Item 161 at that degree) |
| **Part 2 — the correlation as a single sector value, through a discharged transform** | |
| `corrArrayOf`, `corrArray` | the one-label array with coefficient `Σ_χ χ(−1)·a(χ, baseDeg)·a(χ, dirDeg)` at `corrDeg = baseDeg + dirDeg` |
| `corrArray_coeff`, `corrArray_sector` | `(corrArray U N).coeff () corrDeg = (corrArray U N).sector 1 corrDeg z = φ(N)·T^×(N)` for the (unique) one-copy sector `z` |
| `corrArray_sector_rawTypeII` | the same sector value is `φ(N)·(rawTypeII N − nonUnitTypeII N)` |
| `corrArrayOf_coeff_eq_kernel` | the coefficient is the diagonal contraction of the two-copy product `a.prod a` by `corrKernel`: the label pair `(l₁, l₂)` is kept iff `l₁ = l₂`, with multiplier `χ(−1) ∈ ℤ`, at the source degree `pairDeg` |
| `corrTransform` | the explicit `Transform` (the content of `Laws.kernel_copy`): source `a.prod a`, output `corrArrayOf N a`, kernel `corrKernel`, multiplier ring `ℤ`, copy leg `Unit`, `η = 0`, label legs contracted to `()` |
| `pressure_corrArray_le` | for **every** nonarchimedean `v` and every `p : PlanePrice v`, `(corrArray U N).pressure p ≤ (literalCharArray U N).pressure p + (literalCharArray U N).pressure p` (`Transform.pressure` and `Laws.prod`) |
| `corrArray_pressure_le_zero`, `corrArray_pressure_eq_zero_iff` | with the Item 160 valuation the pressure is `≤ 0`, and `= 0` exactly when `unitTypeIIAt U N ≠ 0` (it is `⊥` when the correlation vanishes) |
| **Part 3 — scalability (the Item 167 constraint)** | |
| `corrArrayOf_scaleCoeff` | scaling the legs by `c` scales every coefficient of the encoding by `c²` |
| `corrArray_scalable` | for `c ≠ 0`, `(scaleCoeff (corrArray U N) c).pressure p = (corrArray U N).pressure p`, and the sector value is multiplied by `c` |
| **Part 4 — the `n`-copy split-power form as the output of a transform** | |
| `nCopyArray`, `wordDeg`, `nCorrArrayOf`, `nCopyKernel` | the `n`-copy tensor power of a two-degree array (labels `Fin n → L`, degrees `Deg (Fin n) (Fin n)`), the degree tuple of a word, the output array with coefficient `splitDot f 1 A B` at `corrDeg`, and the kernel that keeps exactly the degree tuples of words of total degree `splitDeg n` |
| `nCorrArrayOf_coeff_eq_kernel`, `nCorrTransform` | the kernel identity and the explicit `Transform` |
| `nCorrArray_sector` | `(nCorrArray U N n).sector 1 corrDeg z = n(n−1)·φ(N)·T^×(N)` |
| `pressure_nCorrArrayOf_le`, `nCorrArray_pressure_le` | for every nonarchimedean `v` and every `p : PlanePrice v`, `(nCorrArray U N n).pressure p ≤ (nCopyArray n (literalCharArray U N)).pressure p` |
| `nCopyArray_pressure_eq_zero`, `nCorrArray_pressure_le_zero`, `nCorrArray_pressure_eq_zero` | with the Item 160 valuation the `n`-copy source has pressure `0`, so the `n`-copy encoding has pressure `≤ 0`, and `= 0` for `n ≥ 2` whenever the correlation is nonzero |

## 3. The encoding, in words

The Item 159 array carries the two legs at two degree atoms: `a(χ) = D_χ` (and `a(1) = 1`) at
`baseDeg`, `b(χ) = conj P_χ` (and `b(1) = 0`) at `dirDeg`. A sector of `n` copies at total degree
`(n − 1)·baseDeg + dirDeg` is a product of `n` coefficients whose degrees sum to that total; its
value is nonzero exactly when one copy sits at `dirDeg` and the other `n − 1` at `baseDeg`, and then
it is `b(i_k)·∏_{j ≠ k} a(i_j)` for the position `k` of the direction copy. Summing over the
`n` positions gives the first split power, and weighting the label tuple by the MA10 sign probe
gives `splitDot (signProbe (charSign N) n) 1 (bridgeA U N) (bridgeB N) = n(n−1)·φ(N)·T^×(N)`
(Part 1). So the `n`-copy split-power form is a signed sum of sector values of the Item 159 array.

The transform form (Part 2) contracts the two label legs of the two-copy product
`(literalCharArray U N).prod (literalCharArray U N)` along the diagonal `χ ↦ (χ, χ)` with the
integral multiplier `χ(−1)` and the degree legs to `baseDeg ⊕ dirDeg`. The output `corrArray U N` has
one label and one nonzero coefficient, and its one-copy sector at `corrDeg` is the correlation
`Σ_χ χ(−1)·D_χ·conj P_χ = φ(N)·T^×(N)`. The contraction is an instance of the library's `Transform`
with multiplier ring `ℤ` (the kernel values are `0` and `±1`), so `Transform.pressure` and
`Transform.pick`/`bound` apply to it, and it is the same content as `Laws.kernel_copy`. Part 4 does
the same for the `n`-copy form: the source is the `n`-copy tensor power of the Item 159 array and
the kernel keeps exactly the degree tuples of the words of total degree `splitDeg n`.

## 4. Scalability (the Item 167 constraint)

The encoding normalizes nothing. Scaling the two legs by `c` scales the encoded correlation by `c²`
(`corrArrayOf_scaleCoeff`), and scaling the encoding itself by `c ≠ 0` multiplies its sector value by
`c` while leaving its pressure unchanged (`corrArray_scalable`). The hypothesis of the
scale-invariance no-go recorded for Item 167 — that the encoding remains valid after uniform
scaling — therefore holds for the encoding chosen here, and that no-go applies to it verbatim.

## 5. What this does not give

* The pressure is `0` for every encoding in this file, so (E) alone produces no contraction:
  Item 165 remains open. Part 0 says more: under the Item 160 valuation no zero-score encoding of
  this shape can produce one, so a strict gain has to come from a negative score or from a different
  valuation — and in either case the magnitude bridge (Item 166) is still missing.
* The sector sum of Part 1 is a *signed* sum over sectors. The pressure is a supremum over nonzero
  sectors and cannot read it; Parts 2 and 4 are the forms in which the correlation is a single sector
  value.
* No price is constructed. The statements that quantify over `p : PlanePrice v` are conditional on
  the existence of such a price (the non-vacuity caveat of `PROBLEM-162.md` §3.4 (3)).
* `corrArray_sector_rawTypeII` uses the MA10 decomposition only; passing from `T^×` to `rawTypeII` is
  MA21.1's `RawTypeIILittleO ↔ UnitTypeIILittleO`.

## 6. Verification

```text
cd ~/github.com/fuck-tencent/goldbach-atg
lake env lean ma23_corr_encoding.lean     # exit 0; only the 29 #print axioms lines
python3 ma23_corr_check.py                # evidence only; all checks pass
```

`ma23_corr_encoding.lean` imports `Mathlib`, `ma10_bridge`, `ma20_literal_encoding`,
`ma20_literal_valuation`, `ma20_literal_rate` and `Pressure.Sector.Proof` (which pulls in
`Transform`, `Comparison` and `Product`); all of these are already built as lake artifacts, so no
`.olean` has to be rebuilt. `#print axioms` on all 29 exported declarations gives
`[propext, Classical.choice, Quot.sound]`.

`ma23_corr_check.py` recomputes the same definitions by brute force in Python (evidence, not proof):
the sector-sum identity for random complex two-degree data and random integer weights (`n = 0..4`);
the MA10 bridge `Σ_χ χ(−1)·D_χ·conj P_χ = φ(N)·T^×(N)` for ten small even `N`; the diagonal kernel
sum over all label pairs; and the sign-weighted `n`-copy sector sum against `n(n−1)·φ(N)·T^×(N)` for
`N = 20, 40, 42` and `n = 1, 2, 3`. All checks pass.

## 7. Files

* `ma23_corr_encoding.lean` — the formalization.
* `ma23_corr_check.py` — the numeric evidence.
* `ma20_literal_encoding.lean`, `ma20_literal_valuation.lean`, `ma20_literal_rate.lean` — Items 159–161.
* `ma10_bridge.lean` — the bridge identity that gives the sector values.
* `PROBLEM-162.md` — §4.1 (E) is the statement this milestone answers.

---

# MA24 — Item 167: no magnitude bridge under the Item 160 valuation, kernel-checked

**Milestone type:** Lean formalization of the no-go recorded for the node
`pressure-magnitude-literal-no-go` (Item 167), i.e. sub-problem M1 of `pressure-magnitude-bridge`
(Item 166). The file `ma24_magnitude_nogo.lean` (namespace `B1B1Port.MA24`, Lean 4.36.0 with the
pinned Mathlib, zero `sorry`, zero `admit`, no `native_decide`, no new `axiom`/`opaque`, axioms
only the usual `propext`, `Classical.choice`, `Quot.sound`) is checked with
`lake env lean ma24_magnitude_nogo.lean`. **Item 162 is not resolved**: no Type-II estimate is
claimed, no strictly contracting comparison (Item 165) and no magnitude bridge for a normalized
encoding or a magnitude-sensitive valuation (Items 168–169) is supplied. No production module,
trusted import list, or platform catalogue was changed.

## 1. Verdict

Item 167 asked for the scale-invariance no-go to be "stated and proved against the (E) interface,
or" for "the normalization that escapes it" to be identified. Both are delivered and
kernel-checked.

* **The no-go.** Let `CorrEncodes U N` be the class of arrays whose one-copy sector at `corrDeg` is
  a nonzero multiple of `φ(N)·T^×(U,N)` — the (E) interface delivered by MA23. The class is closed
  under nonzero coefficient scaling, and for every price `p : PlanePrice literalAV`, every `δ > 0`,
  every `ε` and every `(U,N)` with `N > 1` and `T^×(U,N) ≠ 0`, there is **no** statement of the form

  ```text
  for every encoding a ∈ CorrEncodes U N,   a.pressure p ≤ -δ   ⟹   ‖a.sector 1 corrDeg z₀‖ ≤ ε·N
  ```

  (`not_corrMagnitudeBridge`). The concrete instance `N = 20` uses the MA18 certificate
  `T^×(20) < -2` (`not_corrMagnitudeBridge_20`), and `not_corrMagnitudeBridge_uniform` is the
  resulting refutation of the uniform form of (M) over all even `N`.
* **The premise is not vacuous.** For every `N > 1` and every `δ > 0` the class contains an encoding
  with pressure `≤ -δ`: `corrArrayWithScore U N δ` is `corrArray U N` with the score
  `-δ·(row degree + tap degree)`, and its pressure is exactly `-2δ` whenever the correlation is
  nonzero (`corrArrayWithScore_pressure_eq`, `exists_corrEncodes_pressure_le`). The no-go therefore
  does not wait for (C) to be solved.
* **The escape.** The normalized class (`κ = 1`) contains `corrArray U N` but is not scale-closed
  (`normalized_scaleCoeff_eq_one`), and more generally any nonempty class that fixes a coefficient
  to `1` is not scale-closed (`not_scale_closed_of_coeff_eq_one`).

## 2. What is proved

| declaration | content |
|---|---|
| **Part 1 — the scale-invariance core** | |
| `scaleCoeff_pressure`, `scaleCoeff_pressure_le_iff`, `scaleCoeff_pressure_le_add_iff` | `scaleCoeff a c` has the same pressure as `a` for `c ≠ 0`, so both forms of (C) — `a.pressure p ≤ -δ` and `b.pressure p ≤ a.pressure p + η` — are inherited by the scaled array |
| `scaleCoeff_score`, `scaleCoeff_row`, `scaleCoeff_tap`, `scaleCoeff_label` | the scaling leaves every other datum of the array unchanged, so any side hypothesis reading only those data is scale-invariant as well |
| `exists_scaleCoeff_homogeneous_gt` | for every functional `F` homogeneous of degree `n ≥ 1` in the coefficients with `F a ≠ 0`, and every `B`, some `c ≠ 0` has the same pressure and `B < ‖F (scaleCoeff a c)‖` |
| `exists_scaleCoeff_sector_gt`, `exists_scaleCoeff_sector_gt_of_pressure_le` | the instance `F = a.sector n d z`, with and without the contraction hypothesis |
| `sectorSum_scaleCoeff`, `sectorSum_literalCharArray_scaleCoeff` | the MA23 signed sector sum scales by `c^n` |
| `splitPower_scale`, `splitDot_scale`, `sign_normalized_bridge_scale` | scaling both legs by `c` multiplies the `n`-copy bridge value `n(n−1)·φ(N)·T^×(U,N)` by `c^n` |
| **Part 2 — the (E) interface** | |
| `EncodesAt`, `encodesAt_scaleCoeff`, `EncodesAt.sector_ne_zero` | "the sector value is a nonzero multiple of `v`" is closed under nonzero scaling |
| `CorrEncodes`, `corrValue`, `corrValue_ne_zero`, `corrValue_cutU` | the instance `v = φ(N)·T^×(U,N)` at `(1, corrDeg, corrSectorOne)`; at the canonical cutoff `v = φ(N)·(rawTypeII N − nonUnitTypeII N)` |
| `corrArray_encodes`, `nCorrArray_encodes` | the two MA23 encodings belong to the class (`κ = 1`, and `κ = n(n−1)` for `n ≥ 2`) |
| **Part 3 — the no-go** | |
| `MagnitudeBridge`, `CorrMagnitudeBridge` | the statement that is refuted |
| `not_magnitudeBridge_of_scale_closed` | no scale-closed class containing one contracting array with nonzero sector value admits a magnitude bridge, for any bound `B` |
| `not_bounded_on_pressure_le` | the sharper form: no function of the pressure alone, bounded on the contraction region, bounds the encoded magnitude |
| `not_bounded_of_scale_invariant` | the general principle: no property of arrays that is invariant under nonzero coefficient scaling can bound the magnitude of a nonzero sector value, so the pressure bounds of (C) may be replaced by any scale-invariant side hypotheses |
| `not_corrMagnitudeBridge_of_contracting` | the (E)-interface instance, conditional on the existence of one contracting encoding |
| **Part 4 — non-vacuity** | |
| `negScore`, `withScore`, `pressure_withScore_le`, `corrArrayWithScore` | the score is a free choice of the encoding; the correlation array with the score `-δ·(row degree + tap degree)` |
| `corrArrayWithScore_rate`, `corrArrayWithScore_pressure_le`, `corrArrayWithScore_pressure_eq` | every nonzero sector has rate `-2δ`; the pressure is exactly `-2δ` when the correlation is nonzero, hence `≤ -δ` |
| `exists_corrEncodes_pressure_le` | for every `(U,N)` with `N > 1` and every `δ > 0` the class contains an encoding with pressure `≤ -δ` |
| `not_corrMagnitudeBridge`, `unitTypeIIAt_20_ne_zero`, `not_corrMagnitudeBridge_20` | the unconditional no-go, and its concrete instance at `N = 20` |
| `not_corrMagnitudeBridge_uniform` | the uniform form of (M) over all even `N` is refuted at `N = 20` |
| `corrMagnitudeBridge_imp_estimate` | a (M)-statement whose conclusion is the estimate itself implies the estimate for every `(U,N)`: it is equivalent to it, not a bridge |
| **Part 5 — the escape** | |
| `CorrEncodesNormalized`, `corrArray_normalized`, `normalized_scaleCoeff_eq_one`, `not_scale_closed_of_coeff_eq_one` | the normalized class is not scale-closed; fixing a coefficient to `1` forbids scaling |
| **Part 6 — the `n`-copy encoding** | |
| `nCorrArrayOf_scaleCoeff`, `nCorrArray_scalable` | scaling the legs scales the coefficient by `c^n`; scaling the encoding leaves the pressure unchanged and multiplies the sector value by `c` |

## 3. The statement, in words

The (M)-step of the route has to convert what the calculus produces — a pressure inequality — into
what the arithmetic needs — a bound on the magnitude of the encoded correlation. The only quantity
the calculus attaches to an encoding is its pressure; the only quantity the arithmetic reads off it
is the sector value (or, for the signed sector sum and the split-power form, a quantity homogeneous
in the coefficients). Under `literalAV` the first is invariant under scaling the coefficients by
`c ≠ 0` and the second is multiplied by `c^n`. So no statement that bounds the encoded magnitude by
a function of the pressure can hold on a class of encodings closed under nonzero scaling: the
scaled encodings have the same pressure and arbitrarily large encoded magnitude
(`exists_scaleCoeff_sector_gt`). The class `CorrEncodes U N` is scale-closed because "nonzero
multiple of `φ(N)·T^×(U,N)`" is, and it contains contracting encodings because the score is a free
choice of the encoding; hence `not_corrMagnitudeBridge`.

Two points of scope about the form of the refuted statement. First, it bounds the **encoded
magnitude**, i.e. the sector value. A statement of the literal form "pressure `≤ -δ` implies
`|T^×(N)| ≤ ε·N`" is not refuted by scaling, since its conclusion does not mention the encoding —
but its hypothesis is satisfiable for every `N` and every `δ > 0` by a free score choice
(`exists_corrEncodes_pressure_le`), so it implies the estimate for every `N`
(`corrMagnitudeBridge_imp_estimate`) and is equivalent to it: it carries no information from the
calculus. Second, the bridge has to be a theorem about the pressure inequality, not about one
particular encoding: (C) asserts the existence of an encoding with `pressure ≤ -δ`, and a theorem
that consumes only that inequality necessarily applies to every scaled copy of that encoding.

## 4. Scope and what remains

* **What is closed.** The node `pressure-magnitude-literal-no-go` (Item 167): under the Item 160
  valuation no (M)-statement of the form above exists on a scale-closed class of encodings, and the
  normalization that escapes the argument is identified. The no-go is per `N`: it holds at every
  `N > 1` with `T^×(cutU N, N) ≠ 0`, so a version of (M) asserted only for all sufficiently large
  even `N` is refuted at every such `N`; the repository does not formalize that infinitely many even
  `N` have `T^×(N) ≠ 0` (the kernel-checked instance is `N = 20`, and `T^×(12) = 0` shows that the
  condition is not automatic).
* **What this does not give.** No contraction (Item 165) is supplied, and the witness
  `corrArrayWithScore` is not a candidate for one: its negative score is exactly the free choice
  that (C) would have to justify as a statement about `T^×(N)`. The no-go does not rule out a
  magnitude bridge that (i) uses a normalized encoding (Part 5), (ii) uses an absolute value whose
  price is not scale-blind (Item 168), or (iii) uses a second, archimedean size input or the
  arithmetic of the coefficients rather than the pressure alone (Item 169). It says nothing about
  whether the Type-II estimate is true.
* **The floor from the other side.** The same invariance explains the MA20.3/MA21.2 floor: even
  where a contraction exists, the Item 160 valuation cannot read a magnitude out of it.
* **Non-vacuity caveat.** As in Items 160–161 and 164 the statements quantify over
  `p : PlanePrice literalAV`; no such price is constructed in the repository, so they are
  conditional on its existence. The library contains the ingredients (`Price/HeightProfile.lean`
  builds a `ColdPrice ℂ` from a tight conic profile, and `Price.Height.heightObstruction` supplies
  such a profile unconditionally) but does not export an instance.
* **Dependencies.** `ma24_magnitude_nogo.lean` imports `Mathlib`, `ma10_bridge`,
  `ma20_literal_encoding`, `ma20_literal_valuation`, `ma20_literal_rate`, `ma23_corr_encoding`,
  `ma18_bridge_audit` (only for the `N = 20` certificate `T^×(20) < -2`) and
  `Pressure/Sector/Proof`. `ma23_corr_encoding.olean` has to be built first, since the `ma*` modules
  are not lake roots.

## 5. Verification

```text
cd ~/github.com/fuck-tencent/goldbach-atg
lake env lean -o .lake/build/lib/lean/ma23_corr_encoding.olean  ma23_corr_encoding.lean
lake env lean ma24_magnitude_nogo.lean     # exit 0; only the 36 #print axioms lines
```

`#print axioms` on all 36 exported declarations gives `[propext, Classical.choice, Quot.sound]`. No
numerical claim is made, so no check script is added; the only numerical input is the MA18
certificate `unitTypeII 20 < -2`, which is already kernel-checked in `ma18_bridge_audit.lean`.

## 6. Viewer sync and files

In the viewer, `pressure-magnitude-literal-no-go` (Item 167) is `verified` with evidence
`ma24_magnitude_nogo.lean` and difficulty `0`; its siblings `pressure-magnitude-sensitivity`
(Item 168) and `pressure-magnitude-construction` (Item 169) are unchanged, as are
`pressure-contraction` (Item 165) and `pressure-final-assembly` (Item 162). `ATG.json` is
synchronized with these status changes.

* `ma24_magnitude_nogo.lean` — the formalization.
* `ma23_corr_encoding.lean` — the (E) interface (Item 164).
* `ma20_literal_encoding.lean`, `ma20_literal_valuation.lean`, `ma20_literal_rate.lean` — Items
  159–161.
* `ma18_bridge_audit.lean` — the `N = 20` certificate.
* `PROBLEM-162.md` — §4.1 (M) and §4.2 (sub-problem M) are the statements this milestone answers.

---

# MA25 — Item 168: which absolute values make the price see coefficient magnitude, kernel-checked

**Milestone type:** Lean formalization of the node `pressure-magnitude-sensitivity` (Item 168), i.e.
sub-problem M2 of `pressure-magnitude-bridge` (Item 166). The file `ma25_magnitude_sensitivity.lean`
(namespace `B1B1Port.MA25`, Lean 4.36.0 with the pinned Mathlib and the existing `Pressure/Sector`
library, zero `sorry`, zero `admit`, no `native_decide`, no new `axiom`/`opaque`, axioms only the
usual `propext`, `Classical.choice`, `Quot.sound`) is checked with
`lake env lean ma25_magnitude_sensitivity.lean`. **Item 162 is not resolved**: no Type-II estimate is
claimed, no strictly contracting comparison (Item 165) and no magnitude bridge for a normalized
encoding (Item 169) is supplied. No production module, trusted import list, or platform catalogue
was changed.

## 1. Verdict

Item 168 asked for the determination, per candidate `v : AbsoluteValue K ℝ`, of whether
`PlanePrice v = Price Flat.width v` has a cost that is **not** invariant under coefficient scaling —
the usual Archimedean absolute value on `ℂ`, or a nonarchimedean `v` of the Dwork/Artin–Hasse type
(`v q < 1` for a prime `q`) — together with its consequence for M3 and its interaction with the
MA21.2 floor. All three are delivered and kernel-checked.

* **The exact law, for every `v`.** For every field `K`, every absolute value `v`, every price
  `p : PlanePrice v`, every array `a` and every scalar `c`,

  ```text
  cost (scaleCoeffK a c) p n d = logBot (v (c ^ n)) + cost a p n d
  rate (scaleCoeffK a c) p n d = rate a p n d + log (v c)        (c ≠ 0, sector ≠ 0, n > 0)
  pressure (scaleCoeffK a c) p  = pressure a p + log (v c)       (c ≠ 0)
  ```

  So the price reads coefficient magnitude **exactly** through `log v`, with weight one per copy.
* **The determination.** A price is scale-blind **exactly** when `v` is the trivial absolute value:
  `ScaleBlind v ↔ v = trivAV K`. The Item 160 valuation `literalAV` is therefore the unique
  scale-blind choice, and **every** nontrivial `v` sees magnitude. The Archimedean candidate is
  excluded structurally — `FlexPrice.ultra` forces `IsNonarchimedean v`, so the complex modulus
  admits **no** `PlanePrice` at all.
* **What a magnitude-sensitive valuation sees.** For every `v` and every price,
  `log (v (a.coeff l d)) + a.score d ≤ a.pressure p` for every nonzero coefficient: the precise
  sense in which a nontrivial `v` sees the coefficients, and the generalization of the MA21.2 floor
  (which is the instance `a.coeff l d = 1`). For the (E) encoding of MA23 the pressure is computed
  **exactly**, for every `v` and every price: `pressure (corrArray U N) p = log (v (φ(N)·T^×(U,N)))`.
  Consequently the (C)-statement `pressure ≤ -δ` on that encoding is *equivalent* to
  `v (φ(N)·T^×(U,N)) ≤ e^{-δ}` — a valuation statement about the correlation, not an Archimedean
  one.
* **The consequence for M3.** A magnitude-sensitive valuation does **not** escape the Item 167
  no-go. If `v c₀ < 1` and `1 < ‖c₀‖` — which is automatic for every Dwork-type valuation, with
  `c₀` a rational prime — then for every price, every array with a nonzero sector and every
  `δ, B`, some nonzero scaling has `pressure ≤ -δ` **and** encoded magnitude `> B`. So on the
  scale-closed (E) class no (M)-statement exists for any such `v`, and the no-go is now
  *unconditional*: the scaling itself supplies the contraction, so no free score choice and no
  contracting encoding from (C) is needed. The scaling direction that lowers the pressure is
  exactly the direction that raises the Archimedean magnitude. **M3 therefore still needs a
  normalization plus a second Archimedean size input (or a product formula tying the two); it is a
  different problem, and "just use a nontrivial `v`" is not a route.**

## 2. What is proved

| declaration | content |
|---|---|
| **Part 0 — the exact scaling law, for every `v`** | |
| `scaleCoeffK`, `scaleCoeffK_eq_scaleCoeff` | uniform coefficient scaling over an arbitrary coefficient field; over `ℂ` it is the Item 160 `scaleCoeff` (definitionally) |
| `scaleCoeffK_sector`, `scaleCoeffK_sector_fun`, `scaleCoeffK_sectorView`, `scaleCoeffK_sector_ne_zero_iff`, `scaleCoeffK_scaleCoeffK`, `scaleCoeffK_one` | the sector scales by `c ^ n`, the sector view and the score/placements/label are unchanged, and for `c ≠ 0` the nonzero sectors are the same |
| `cost_scaleCoeffK` | `cost (scaleCoeffK a c) = logBot (v (c ^ n)) + cost a` |
| `rate_scaleCoeffK` | `rate (scaleCoeffK a c) = rate a + log (v c)` for `c ≠ 0`, `n > 0`, sector `≠ 0` |
| `pressure_scaleCoeffK` | `pressure (scaleCoeffK a c) = pressure a + log (v c)` for `c ≠ 0` |
| **Part 1 — the determination** | |
| `ScaleBlind`, `scaleBlind_iff_eq_trivial` | `ScaleBlind v ↔ v = trivAV K`: scale-blindness is exactly the trivial absolute value |
| `literalAV_scaleBlind` | the Item 160 valuation is scale-blind |
| `cost_scaleCoeffK_eq_of_scaleBlind`, `pressure_scaleCoeffK_eq_of_scaleBlind` | for scale-blind `v` the cost and the pressure are invariant (the Item 160 statement, for every scale-blind `v`) |
| `cost_scaleCoeffK_ne_of_not_scaleBlind` | for `v c ≠ 1` the cost of a nonzero sector **changes** under scaling by `c`: a nontrivial `v` sees magnitude |
| `exists_v_lt_one_of_not_scaleBlind` | every nontrivial `v` has an element of absolute value `< 1` |
| `isEmpty_planePrice_of_not_isNonarchimedean`, `not_isNonarchimedean_of_one_add_one` | no `PlanePrice` exists over a `v` that is not nonarchimedean |
| `complexAV`, `complexAV_apply`, `not_isNonarchimedean_complexAV`, `isEmpty_planePrice_complexAV` | the usual Archimedean absolute value on `ℂ` is not nonarchimedean, hence admits **no** `PlanePrice`: the Archimedean candidate is not a candidate |
| **Part 2 — what a magnitude-sensitive valuation sees** | |
| `log_v_coeff_add_score_le_pressure` | for every `v`, every price and every nonzero coefficient, `log (v (a.coeff l d)) + a.score d ≤ a.pressure p` |
| `pressure_nonneg_of_coeff_eq_one`, `literalCharArray_pressure_nonneg_v` | the MA21.2 floor, re-derived as the instance `a.coeff l d = 1`: the bare Item 159 array has `pressure ≥ 0` for **every** `v` and **every** price |
| `pressure_scaleCoeff_literalCharArray` | the floor is not scale-invariant: scaling the Item 159 array by `c` shifts its pressure by exactly `log (v c)` |
| `cost_eq_logBot_of_trivial_placements` | general-`v` form of MA23's `cost_eq_zero_literalAV`: with trivial label view and origin placements the cost is `logBot (v (·))` at a largest entry |
| `corrArray_coeff_eq`, `cost_corrArray`, `rate_corrArray` | every nonzero `n`-copy sector of the MA23 correlation encoding has cost `logBot (v (κ ^ n))` and rate `log (v κ)`, where `κ = φ(N)·T^×(U,N)` |
| `pressure_corrArray` | **the exact pressure of the (E) encoding for every `v` and every price:** `pressure (corrArray U N) p = log (v (φ(N)·T^×(U,N)))` |
| `corrArray_pressure_le_iff` | `(corrArray U N).pressure p ≤ -δ ↔ v (φ(N)·T^×(U,N)) ≤ e^{-δ}`: what a magnitude-sensitive valuation buys for (C) |
| **Part 3 — the consequence for M3** | |
| `MagnitudeBridgeV` | (M) for an arbitrary valuation: on every member of the class, `pressure ≤ -δ` bounds the encoded magnitude by `B` |
| `exists_scaleCoeff_pressure_le_sector_gt` | for `v c₀ < 1` and `1 < ‖c₀‖`, every price, every array with a nonzero sector and non-`⊤` pressure, and every `δ, B`: some nonzero scaling has `pressure ≤ -δ` and encoded magnitude `> B` |
| `not_magnitudeBridgeV_of_scale_closed` | no (M)-statement on a scale-closed class, for any such `v` — **unconditionally**, no contracting encoding has to be supplied |
| `CorrMagnitudeBridgeV`, `not_corrMagnitudeBridge_v` | the (E)-interface instance: for every such `v`, every price, every `δ`, every `ε` and every `(U, N)` with `N > 1` and `T^×(U,N) ≠ 0`, no statement of the form "on every encoding of `φ(N)·T^×(U,N)`, `pressure ≤ -δ` implies encoded magnitude `≤ ε·N`" holds |
| `not_corrMagnitudeBridge_v_20` | the concrete instance at `N = 20`, from the MA18 certificate `T^×(20) < -2` |
| `not_corrMagnitudeBridge_v_of_prime` | **the Dwork/Artin–Hasse candidate:** if `v q < 1` for a prime `q ≥ 2`, the hypothesis is automatic with `c₀ = q`, so the Dwork-type valuation sees coefficient magnitude and still gives no magnitude bridge |

## 3. The determination, in words

The price structure records coefficient magnitude in exactly one place: `FlexPrice.val_smul`,
`val L (c • T) = logBot (v c) + val L T`. Everything else — the direct-sum law, the kernel
monotonicity, the tensor-product law — is insensitive to the scalar. So the whole question "which
`v` makes the price see coefficient magnitude" is the question "for which `v` is `log v` nonzero on
some scalar", and the answer is: for every `v` except the trivial one. Under `literalAV` the
valuation term is identically `0`, which is why the Item 161 value `0` and the Item 167 scale
invariance hold; under any nontrivial `v` the term is a genuine `log v`-magnitude, and since the
sector of `n` copies is scaled by `c ^ n`, the rate and the pressure move by exactly `log (v c)`
per copy. The exact pressure law `pressure (scaleCoeffK a c) = pressure a + log (v c)` is proved
for **every** absolute value and **every** price, and specializes to MA20's
`pressure_scaleCoeff_literalAV` when `v` is scale-blind.

The Archimedean candidate does not need a separate analysis: `FlexPrice.ultra : IsNonarchimedean v`
is a field of the structure, so a `PlanePrice` exists only over a nonarchimedean `v`, and the
complex modulus fails the ultrametric inequality at `1 + 1`. The price can therefore never read an
Archimedean coefficient magnitude; what it can read is a nonarchimedean one, and only that.

What a nontrivial `v` buys is real but narrow. The entry bound `entry_le_cost` makes the pressure
see every coefficient from below (`log (v (a.coeff l d)) + a.score d ≤ a.pressure p`), so the MA21.2
floor of the bare Item 159 array is the instance `a.coeff l d = 1` — and it holds for **every** `v`,
including the nontrivial ones, so a strict contraction on the bare encoding still cannot come from
the valuation alone. For the (E) encoding of MA23 the value is computable: the one-label array with
the single coefficient `κ = φ(N)·T^×(U,N)` at `corrDeg` has `cost = logBot (v (κ ^ n))` on every
nonzero `n`-copy sector and therefore `pressure = log (v κ)` exactly. So with a magnitude-sensitive
valuation the pressure statement of (C) is not the vacuous `0 ≤ 0` of Item 161 but the genuine
arithmetic statement `v (φ(N)·T^×(U,N)) ≤ e^{-δ}`. That is a valuation statement about the
correlation, and it is the precise content that M2 adds to the route.

It does not, however, produce a magnitude bridge. If `v` has an element `c₀` that is `v`-adically
small and Archimedeanly large — automatic for every Dwork-type valuation, since a rational prime
`q` with `v q < 1` has `‖q‖ = q > 1` — then scaling the encoding by `c₀ ^ k` drives the pressure to
`-∞` (by `k · log (v c₀)`) while the encoded magnitude grows like `‖c₀‖ ^ (k·n)`. The direction that
makes the calculus contract is exactly the direction that makes the encoded number large. Hence
`not_corrMagnitudeBridge_v`: for every such `v` and every price over it, no (M)-statement holds on
the scale-closed (E) class, and — unlike the Item 167 no-go — this needs no contracting encoding
from (C) and no free score choice, because the scaling itself produces encodings with arbitrarily
negative pressure. The Item 167 escape (a normalized encoding) is unaffected by the choice of `v`,
and remains the only escape; a magnitude-sensitive valuation changes *what* the pressure means, not
*whether* it bounds the encoded magnitude.

## 4. Scope and what remains

* **What is closed.** The node `pressure-magnitude-sensitivity` (Item 168): the determination per
  candidate `v`, its consequence for M3, and its interaction with the MA21.2 floor. The
  determination is exhaustive over all `v : AbsoluteValue K ℝ` (Part 0 and Part 1 are stated for an
  arbitrary field `K`), and the two candidates named in the node are covered explicitly: the
  Archimedean modulus admits no price (`isEmpty_planePrice_complexAV`), and the Dwork/Artin–Hasse
  candidate `v q < 1` sees magnitude and still has no bridge (`not_corrMagnitudeBridge_v_of_prime`).
* **What this does not give.** No contraction (Item 165) and no magnitude bridge for a normalized
  encoding (Item 169) is supplied. In particular `pressure_corrArray` computes the pressure of the
  (E) encoding, but the pressure of a *contracting* transform of it is not computed for any `v`; the
  exact value `log (v κ)` is the value of the bare encoding.
* **The hypothesis `v c₀ < 1 ∧ 1 < ‖c₀‖` is honest, not an artifact.** The scaling no-go of Part 3
  needs one element that is `v`-adically small and Archimedeanly large. Every Dwork-type valuation
  has one (`c₀ = q`), and more generally every `v` that is nontrivial on `ℚ` does: a nonarchimedean
  `v` has `v n ≤ 1` on the integers, so nontriviality on `ℚ` forces `v q < 1` for some prime `q ≥ 2`,
  and `‖q‖ = q > 1`. For a hypothetical nonarchimedean `v` on `ℂ` that is trivial on `ℚ` and whose
  `v`-small elements are all Archimedeanly bounded, the scaling argument of Part 3 does not apply;
  such a valuation is in any case non-canonical on `ℂ`, and the question would then be about that
  valuation's arithmetic, not about the sector calculus. This is recorded as a scope note, not as a
  gap in the determination: Parts 0–2 hold for every `v` without any hypothesis.
* **Non-vacuity caveat.** As in Items 160–161, 164 and 167 the statements quantify over
  `p : PlanePrice v`; no such price is constructed in the repository, so they are conditional on its
  existence. The library contains the ingredients for a nontrivial `v` as well:
  `Price/Envelope/Admissible.lean` builds admissible `FlexPrice Plane v` for every nonarchimedean
  `v` (`exists_approx`), and `Price/Envelope/Close.lean` upgrades a wire-tight admissible point to a
  `PlanePrice v`; neither is exported as an instance.
* **Interaction with the other no-gos.** The MA21/MA22 obstructions on M3 (transport-invariance and
  sparse rational changes of the prime weights) are untouched: `pressure_corrArray` is a statement
  about the price of one fixed array, not a predicate on a weight class. The MA21.2 floor is
  re-derived and generalized here; `ma21_floor.lean` is unchanged.

## 5. Verification

```text
cd ~/github.com/fuck-tencent/goldbach-atg
lake env lean -o .lake/build/lib/lean/ma24_magnitude_nogo.olean  ma24_magnitude_nogo.lean
lake env lean ma25_magnitude_sensitivity.lean     # exit 0; only the 41 #print axioms lines
```

`#print axioms` on all 41 exported declarations gives `[propext, Classical.choice, Quot.sound]`. No
numerical claim is made, so no check script is added; the only numerical input is the MA18
certificate `unitTypeII 20 < -2`, already kernel-checked in `ma18_bridge_audit.lean`.

## 6. Viewer sync and files

In the viewer, `pressure-magnitude-sensitivity` (Item 168) is `verified` with evidence
`ma25_magnitude_sensitivity.lean` and difficulty `0`; its sibling `pressure-magnitude-construction`
(Item 169) is unchanged, as are `pressure-contraction` (Item 165) and `pressure-final-assembly`
(Item 162). `ATG.json` is synchronized with this status change.

* `ma25_magnitude_sensitivity.lean` — the formalization.
* `ma24_magnitude_nogo.lean` — the (E) interface class `CorrEncodes` and the Item 167 no-go.
* `ma23_corr_encoding.lean` — the (E) encodings (Item 164).
* `ma20_literal_encoding.lean`, `ma20_literal_valuation.lean`, `ma20_literal_rate.lean` — Items
  159–161.
* `ma21_floor.lean` — the MA21.2 floor, re-derived and generalized here.
* `ma18_bridge_audit.lean` — the `N = 20` certificate.
* `PROBLEM-162.md` — §4.1 (M) and §4.2 (sub-problem M) are the statements this milestone answers.

---

# MA26 — Item 165, (C3): a sharp lower bound for the separate-prime-output certificate class

**Milestone type:** an external paper result (`Item-165-C3.pdf`, written against `PROBLEM-165.md`),
independently audited by hand; no Lean formalization is claimed and no Type-II estimate is claimed.
No production module, trusted import list, or platform catalogue was changed. **Item 165 is not
resolved**: the result is a scoped no-go for one natural family of certificates, not a refutation of
the node.

## 1. Verdict

The document delivers the second form of (C3) from `PROBLEM-165.md` §0 — "any contraction
certificate of a natural, explicitly specified shape is impossible" — with all constants, plus a
sharpness example. The shape is the **separate-prime-output** class:

* the two prime bases `q, s` underlying the von Mangoldt weights are separately readable at two
  sites `y, x` at distance `D_N ≥ d₀ > 0`;
* the **matrix** of prime contributions (not only its sum) is recoverable from `k_N` copies of the
  array by a sum of `J` pure local kernels of bounded degree support, at cost `B_N` satisfying
  `k_N A_N^* + B_N ≤ (4/5 − ε)·D_N·log N` for some `0 < ε ≤ 4/5` and some baseline `A_N^*`;
* the valuations satisfy `−log v_N(ℓ) ≤ c₀` on rational primes (automatic for a fixed `v`).

For every such certificate the pressure obeys, along an unbounded sequence of even `N`,

```latex
k_N\,P(b_N)+B_N\;\ge\;\Bigl(\tfrac45-o(1)\Bigr)\,D_N\log N ,
```

and quantitatively `P(b_N) − A_N^* ≥ ε D_N L/(2k_N) > 0` once `L ≥ (6K₀/ε)²`. So in this class there
is **no** uniform `P(b_N) ≤ 0`, and a fortiori no uniform `P(b_N) ≤ −δ`. Equivalently: a contraction
in this class needs a score/valuation gain of at least `(4/5)·D·log N` **per copy**, while the
counting half of the calculus (`Transform.pick`, `Graded.count`) supplies only `o(1)` per copy — so
the gain would have to come from the additive score, which is exactly the "free score" territory that
`PROBLEM-165.md` §5 B3 rules out as unjustified. The class is **not vacuous** (the sharpness example
is in it with `k = J = 1` and `B = 0`), and the exponent `4/5` is optimal for the class.

**Item 165 stays open.** The existing (E) encodings are outside the class: their labels are
characters, and the prime structure sits inside the coefficients `D_χ`, `conj P_χ`; once the
character legs are contracted — which is exactly what turns the correlation into a single sector
value — the prime-pair matrix is no longer locally recoverable, so the recovery hypothesis fails.

## 2. The statement

For `q, s` primes below `N` put

```latex
C_N(q,s)=\varphi(N)\!\!\sum_{\substack{\alpha,\beta\ge 1,\ m>U,\ q^{\alpha}>U\\
m q^{\alpha}+s^{\beta}=N,\ 2m q^{\alpha}<N,\ (s^{\beta},N)=1}} a_m ,
\qquad
W_N(q,s)=(\log q)(\log s)\,C_N(q,s),
```

so that `Σ_{q,s} W_N(q,s) = φ(N)·T^×(N)` exactly (the `q^α`, `s^β` grouping of the Type-II pairs).
Let `b = b_N` be a graded array with additive score `σ`, `k = k_N ≥ 1`, and for a word
`z = ((l_i,d_i))_{i≤k}` write `A(z) = Π_i b(l_i,d_i)` and `d(z) = Σ_i d_i`. The certificate
hypothesis is a refinement of the scalar readout into the **matrix identity**

```latex
W_N(q,s)=\sum_{j=1}^{J}\sum_z A(z)\,F_j(z,q,s),
```

each `F_j` pure over the word view times the two output atoms and vanishing outside a finite box in
the degree coordinates, with the recovery cost

```latex
h_j=\max_{A(z)G_j(z,q,s)\neq 0}\bigl(\log v(G_j(z,q,s))-\sigma(d(z))\bigr),
\qquad
B_N=D\log\sum_{j=1}^{J}e^{h_j/D},\qquad G_j=\frac{F_j}{(\log q)(\log s)} .
```

**Theorem (Item-165-C3).** Suppose `D_N ≥ d₀ > 0` and `−log v_N(ℓ) ≤ c₀` for every rational prime
`ℓ`. For any `0 < ε ≤ 4/5` and finite baselines `A_N^*` satisfying eventually
`k_N A_N^* + B_N ≤ (4/5 − ε)·D_N·log N`, one has `P(b_N) > A_N^*` at arbitrarily large even `N`.

With trivial `v`, zero score and `J = 1` this reads `k_N P(b_N) ≥ (4/5 − o(1))·D_N·log N`.

## 3. The proof, in outline

1. **An arithmetic diagonal of near-maximal size.** For every prime `r ≥ 2^{16}`, with `X = r^5`,
   `L = log X`, `u = ⌈8 log₂ L⌉`, some even `X/(32L) < N < X` satisfies: `C_N` contains
   `−φ(N)·I_R` with `R ≥ X^{4/5}/(2^{13}L^3)`, and `ν_ℓ(φ(N)) ≤ u(u+1)` for every prime `ℓ`. The
   construction takes `q ∈ (r, r^4/(32L)]`, `s ∈ (X/(32L), X/2]`, `N = rq + s`, discards the moduli
   with `ω(n) > u` or `ℓ^u | n` or `ℓ^u | p − 1` for some `p | n` (at most `8X/L^7 ≤ X/(32L)`
   integers), and averages over the surviving moduli. Each diagonal entry is `φ(N)·a_r = −φ(N)`
   because `U < r` forces `a_r = μ(r) = −1`, and every off-diagonal entry vanishes because
   `s_j > N/2` forces `β = 1` and then `q_i^α | r q_j`.
2. **The two-site price.** The width of `{x,y}` is `√(2π)·E[(g·(y−x))₊] = D`, and the axioms give
   `V(cI_R) = log v(c) + D log R` and `V(Σ_i M_i) ≤ D log Σ_i exp(V(M_i)/D)`; restriction to a
   submatrix cannot increase the price. Page 6 of the document also realizes the two-site price
   explicitly as `V_D(M) = D log Σ_{i≥1} s_i(M)^{1/D}` with `s_i(M)` the `v`-distance from `M` to
   the matrices of rank `< i`, and shows that any global price must agree with it there.
3. **From local recovery to a pressure bound.** For one pure kernel `G`, with `Y(q,s) = Σ_z A(z)G(z,q,s)`,
   the document proves `V(Y) ≤ k·P(b) + h`. The argument takes `t` copies, groups the input words by
   total degree and by the **histograms of the local factor values across the `t` copies** — which
   makes the restricted kernel have a constant `v`-value `c` on each group, so that dividing by `c`
   makes it integral everywhere, as kernel monotonicity requires — and then recombines the
   `(ktM+1)^g·(t+1)^a` groups. The score cancels: `cost(kt,d) ≤ kt·P(b) − σ(d)` against
   `log v(c) ≤ t·h + σ(d)`. Letting `t → ∞` at fixed `N` gives the inequality with no exchange of
   limits.
4. **The contradiction and the sharp exponent.** Summing over `j` gives
   `V(C_N) ≤ k_N P(b_N) + B_N`, while the diagonal gives
   `k_N P(b_N) + B_N ≥ D_N log R + log v_N(φ(N))`. At most one rational prime has `v_N(ℓ) < 1`
   (Bézout), so `log v_N(φ(N)) ≥ −c₀ u(u+1)`. With `K₀ = 16 + 182c₀/d₀` and
   `L ≥ (6K₀/ε)²` this yields `P(b_N) − A_N^* ≥ ε D_N L/(2k_N) > 0`. The sharpness example — the
   degree-free array with labels `(q,s)` and coefficients `W_N(q,s)`, `q` visible at `y`, centered
   at `0` — has `P = D log m_N` and `limsup_{N→∞, 2|N} P/(D log N) = 4/5`, so the leading coefficient
   cannot be increased for this class.

## 4. Independent audit

The argument was checked line by line against the framework definitions in the repository
(`Price/Defs.lean`, `Price/Basic.lean`, `Price/View/API.lean`, `Price/View/Sum.lean`,
`Pressure/Sector/{Defs,Basic,Rate,Law,Comparison,Count,Kernel}.lean`,
`Pressure/Tag/Contraction.lean`, `Tensor/Flat/Defs.lean`). **No mathematical error was found.** The
checks performed:

* the Erdős count `π(z) ≥ z/(4 log z)` for `z ≥ 8`, the interval counts `|Q| ≥ r^4/(256L^2)` and
  `|S| ≥ X/(16L)`, the discarding count `≤ 8X/L^7 ≤ X/(32L)`, the totient bound, the averaging step
  and the diagonal/off-diagonal analysis;
* the two-site identities, including the width computation `w({x,y}) = D`, the value
  `V(cI_R) = log v(c) + D log R` (direct-sum axiom on the single-entry blocks plus the rank/determinant
  lower bound), the subadditivity bound (the discharged `cost_exists_term`), and the explicit
  realization `V_D` with its uniqueness;
* the kernel/histogram estimate, including purity of the box and histogram masks over the sector
  view, the constant-`v` kernel on each group, the cancellation of the score, and the `t → ∞`
  threshold;
* the final constants (`u ≤ 12 log L + 1`, `u(u+1) ≤ 182(log L)²`, `3 log L + 13 log 2 ≤ 16(log L)²`,
  `max z²e^{−z/2} = 16/e² < 3`) and the sharpness computation `limsup = 4/5`.

Expository points, none of them errors: the maximum in `h_j` should be read over all triples
`(z,q,s)`; the histogram restriction is best stated as a condition on the local data at one site
across all `kt` copies; the price-zero claim for a single-column block in the sharpness example is
more directly the purity statement `val_pure`; and the `t`-threshold on p. 4 is stated with a square
where `t ≥ 2Dg log(kM+1)/ρ` already suffices.

## 5. Scope: what is and is not ruled out

* **Ruled out.** Uniform `P(b_N) ≤ −δ` (indeed uniform `P(b_N) ≤ 0`) for certificates of the stated
  shape, for every absolute value with `−log v_N(ℓ) ≤ c₀` on the rational primes — in particular for
  the trivial valuation with zero score and `J ≤ N^{4/5−ε}`. Along the constructed moduli the
  pressure is at least `(4/5 − o(1))·D log N / k_N − B_N/k_N`.
* **Not ruled out.** (i) Encodings that sum the prime indices before they can be recovered
  separately — in particular the Item 159/164 encodings, whose labels are characters; (ii) shrinking
  `D_N`; (iii) recovery cost `B_N ≥ (4/5)·D_N·log N`, i.e. a score or valuation budget of that size.
  The document states all three explicitly.
* **Not claimed.** The existence of a global price (the theorem is conditional on it, except for the
  two-site-supported special case, which is unconditional through the explicit `V_D`), the magnitude
  bridge (Item 166), and the Type-II estimate.
* **What would turn this into a refutation of Item 165.** The missing step is to show that *every*
  legitimate encoding of the correlation — any array satisfying (i)–(v) of `PROBLEM-165.md` §4 —
  necessarily admits a recovery identity of the stated shape with `D_N ≥ d₀` and
  `B_N ≤ (4/5−ε)·D_N·log N`, or else that violating these costs is itself impossible. That step is
  not established, and the document does not claim it.

## 6. Viewer sync and files

In the viewer the result is recorded as a **split**. `pressure-contraction` (Item 165) moves from
`unstarted` to `pending` and is resized to the remaining contraction problem, with difficulty
unchanged at `1.0`; the closed route becomes its child `pressure-contraction-separate-primes`
(Item 170, `dead`, difficulty `0`, `offPath`), which carries the certificate class, the sharp bound,
the arithmetic and price ingredients, the sharpness example and the explicit list of what is *not*
ruled out. The parent keeps one sentence and a pointer to the child. `ATG.json` records the new
milestone, the evidence and the split.

* `Item-165-C3.pdf` — the paper result (6 pages).
* `PROBLEM-165.md` — the self-contained problem statement the paper answers, including the (C1)/(C2)/(C3)
  acceptance criteria and the boundary facts B1–B7.
* `ma21_floor.lean`, `ma20_literal_rate.lean`, `ma23_corr_encoding.lean`, `ma24_magnitude_nogo.lean`,
  `ma25_magnitude_sensitivity.lean` — the kernel-checked boundaries quoted in the audit.

---

# MA27 — Item 165, (C1): a strict contraction from prime-power support, and (C3) refuted

**Milestone type:** an external paper result (`Item-165.pdf`, written against `PROBLEM-165-v2.md`),
independently audited by hand, with two numerical checks of the audit. No Lean formalization is
claimed and no Type-II estimate is claimed. No production module, trusted import list, or platform
catalogue was changed. **Item 165 is resolved as a component verdict**; the route still needs the
magnitude bridge (Item 166/169).

## 1. Verdict

The document delivers `(T-yes)` in the sense of `PROBLEM-165-v2.md` §0, and with it (C1); it also
delivers (C2) and refutes (C3). The construction is a law-7 transform `a → b` on labels
`(k,h) ∈ Ω²` (with `Ω = {1 ≤ k < N/2 : (k,N) = 1}`) and one row leg per nonempty `A ⊆ Ω`:

```latex
F(k)=\sum_{\substack{mn=k\\ m,n>U}}a_m\Lambda(n),\qquad
G(k)=\Lambda(N-k),\qquad B=\operatorname{supp}G,
```

so that `T^\times(N)=\langle F,G\rangle`, with

```latex
a\bigl((k,h),e_\Omega\bigr)=\varphi(N)F(k)G(h),\qquad
b\bigl((k,h),e_A\bigr)=\varphi(N)F(k)G(h)\mathbf 1_{k=h\in A}\quad(\varnothing\ne A\subseteq B),
```

the `ℤ`-valued kernel `K((k,h),d,e)=\mathbf 1_{d=e_\Omega}\sum_{\varnothing\ne A\subseteq B}
\mathbf 1_{e=e_A}\mathbf 1_{k=h\in A}`, and the shared score

```latex
\sigma(e_A)=\log\frac{\|F_A\|_2}{\|F\|_2}
```

(the sharp relative norm of a linear functional on the support `A`, determined by `F` alone). Then,
for one fixed price over the trivial absolute value and for every even `N` with `L=\log N\ge 10^{40}`,

```latex
P_p(a)=0,\qquad
P_p(b)=\log\frac{\|F_B\|_2}{\|F\|_2}\;\le\;-\log 2 .
```

The one-copy sector sum of `b` at `e_B` is exactly `\varphi(N)T^\times(N)`. The gain is the sieve
theorem

```latex
\frac{\|F_B\|_2^2}{\|F\|_2^2}\;\le\;10^{15}\frac{(\log L)^2}{L},
```

i.e. the `L²`-mass of the first leg on the products `k=mn` for which `N-k` is a prime power is a
vanishing fraction of its total mass. The paper states plainly that this gives no `o(N)` bound: the
bridge it supplies is Cauchy–Schwarz, `|T^\times|\le e^{P_p(b)}\|F\|_2\|G\|_2=\|F_B\|_2\|G\|_2`, and
`\|F\|_2\|G\|_2\ge NL/400`.

**Item 165 is therefore closed positively as a component verdict.** Its dead child
`pressure-contraction-separate-primes` (Item 170, MA26) is unaffected: the new encoding keeps the
labels as *products* `k=mn`, so the prime indices are hidden inside the coefficients — the escape
hatch H1 of MA26.

## 2. What is proved, and how

* **Calculus part.** `P_p(a)=0` by B1 (`\sigma(e_\Omega)=\log 1=0`). The kernel is pure — trivial
  label view and origin placements make the label and both degrees visible at the origin — and
  `ℤ`-valued, so law 7 applies with multiplier ring `ℤ`. The contributing score differences are
  `\sigma(e_A)-\sigma(e_\Omega)=\log(\|F_A\|_2/\|F\|_2)\le\log(\|F_B\|_2/\|F\|_2)`, attained at
  `A=B`; the counting charge is zero because the only contributing source total is `mn\,e_\Omega`,
  so `|t|=1`. The floor at `e_B` gives the matching lower bound, so `P_p(b)` is *exactly* the log of
  the improved Cauchy–Schwarz factor.
* **Arithmetic part.** (i) `a_{mp}=a_m` for `p>U`, and at most four primes per product, hence
  `D\le\|F_1\|_2^2\le4D` with `D=\sum_{m\in\mathcal M}a_m^2D_m`,
  `D_m=\sum_{U<p<X_m,\ p\nmid N}(\log p)^2`. (ii) A dyadic-interval lower bound `D\ge NL/4000`,
  `E^*=L^2J/25\in[D/25,D]`, `V=\|G\|_2^2\ge NL/8`. (iii) A uniform two-prime sieve
  `|\mathcal S|\le 2\cdot10^{11}H(\log L)^2/L^2` for `r\in(U,X_m)` with both `r` and `N-mr` prime,
  by a Fourier/Selberg argument with `W=6mN`, `Q=N^{1/20}`. (iv) The thin interval
  `H_m<X_m/L^4` and the proper prime powers on either leg contribute `O(N/L^3)`. (v)
  `\|F_B\|_2^2\le 8RD+484N/L^3` with `R=3\cdot10^{12}(\log L)^2/L`, and
  `\|F\|_2\ge\frac34\sqrt D`.

## 3. Independent audit

The argument was checked line by line against the framework definitions used in the repository.
**No unfixable error was found.** Checks performed:

* the same-sign lemma, the "at most four primes" bound, and both inequalities of (5);
* the dyadic lower bound `D\ge NL/4000`, the bounds on `E^*` and `V`, and the error term in
  `D_m\ge LH_m/12` (with the noted slip below);
* the Fourier inequality `\sum_{(a,d)=1}|S(a/d)|^2\ge|\mathcal S|^2\prod_{\ell\mid d}2/(\ell-2)`,
  by hand for `d=\ell` and `d=15` and numerically for `d` up to `3\cdot5\cdot7\cdot11` (minimum
  ratio exactly `1.0`, never below); the squarefree extraction `Z\ge M^2/4`; the inverse Euler
  product bound `\le 10^3\log L` (including `4/(y\log y)\cdot\log(\lfloor y\rfloor!)\le4` and
  `\zeta(1+1/\log y)=\log y+\gamma+O(1/\log y)\le1+\log y`);
* the final constants `32R+7\,744\,000/L^4\le10^{15}(\log L)^2/L`;
* a numerical sanity check of the arithmetic core:
  `\|F_B\|_2^2/\|F\|_2^2=0.304,\,0.237,\,0.180,\,0.161` at `N=10^3,10^4,10^5,10^6` — decreasing and
  slightly above `1/\log N`, consistent with the claimed bound.

Defects found, none of them fatal:

1. **A false inequality on p. 5 (repairable).** `Σ_{m∈I}τ_4(m)≤4[M_0L^{-4}(1+L)^3+M_0(1+L)^2]≤40M_0/L`:
   the second term is `~4M_0L^2`, so the last step does not follow. The fix is to use that the largest
   of four factors is `≥m^{1/4}`, hence the complementary product is `≤M_0^{3/4}`; then the second
   term is `4M_0^{3/4}(1+L)^2≤8M_0/L` for `L≥10^{40}` and the conclusion survives. Without the fix
   the thin-interval contribution is `~6N`, not `60N/L^3`.
2. **Garbled justification.** `τ(k)≤N^{1/40}` is true for `L≥10^{40}`, but "primes below `2^{50}`
   contribute a factor at most `(1+2L)^2`" is false (a primorial of the primes below `2^{50}` has
   `τ=2^{π(2^{50})}`).
3. **Inconsistent display in (1).** The derivation gives
   `\|F_B\|_2^2/\|F\|_2^2≤10^{15}(\log L)^2/L`, i.e. `\|F_B\|_2/\|F\|_2≤10^{7.5}(\log L)/\sqrt L`;
   the displayed `log((1/2)10^{15}(\log L)^2/L)` is not that. The final `≤-\log 2` is correct.
4. **Prose/display mismatch.** "At most `2LN` values of `k`" does not match
   `\|(F_1)_{B_2}\|_2^2≤2N^{11/20}L^3`, which needs `|B_2|≤2N^{1/2}L` (true).
5. **Inaccurate local description.** The sieve factor `1-\mathbf 1_{r\bmod\ell\in\{0,N/m\}}` has mean
   `(\ell-2)/\ell` and mean square `(\ell-2)/\ell`, not "zero mean and mean square
   `(\ell-2)/\ell^2`". The inequality it supports is nevertheless correct.
6. **Minor.** The error term `4\cdot10^5\cdot6^5X_m/L^5+2L` should carry `~L^2` for the removal of the
   primes dividing `N`; negligible at `L≥10^{40}`.

**Unverifiable dependency.** The price is built from "one compatible Euclidean spectral system over
`ℂ` in dimension two by [1, Def. 3.4, Thm. 3.15(3)]" (arXiv:2611.38525), via
`val(L,T)=w(S)\log\Phi_S(T_S)`; the axiom verification is a sketch, and two points deserve scrutiny:
independence of the value from the *choice* of the containing site set `S`, and
`\Phi_S(T_S)\ge1` for nonzero `T` (otherwise `val` could be negative, contradicting `cost≥0` over the
trivial valuation). Existence of a price over the trivial valuation on `ℂ` is not in doubt — the
library contains one (a cold price from a tight conic profile) — but the paper's specific
construction rests on the citation.

## 4. Scope

* **What is closed.** `pressure-contraction` (Item 165): a strictly contracting comparison now
  exists, with `\delta=\log 2`, for every even `N` with `\log N\ge10^{40}`, with a shared
  norm-calibrated score and an explicit law-7 transform. (C2) is delivered as well (the scalar test
  `|t|^2≤\tfrac{61}{768}E^*V` suffices, with the side bounds proved and the non-vacuity conditions
  N1–N5 checked); (C3) is refuted, since a contraction exists.
* **What this does not give.** No Type-II estimate and no magnitude bridge. The bridge supplied by
  this construction is Cauchy–Schwarz, and `\|F\|_2\|G\|_2\ge NL/400`, so the resulting bound is
  larger than `N`. The contraction measures how much support the diagonal discards; it gives no
  control on the signs of the surviving terms.
* **Relation to MA26.** The scoped no-go of MA26 (Item 170) stands: the new encoding evades it
  through the escape hatch H1, since its labels are the products `k=mn` and the prime indices are
  not separately readable.
* **Not Lean-verified.** The proof is paper-level. The natural next steps are (i) the thin-interval
  fix of defect 1, (ii) a Lean formalization of the transform and of the pressure identity, and
  (iii) the price, which should be replaced by the library's own cold price over the trivial
  valuation if the cited construction is not formalized.
* **Threshold.** `L=\log N\ge10^{40}` is far beyond numerical reach; the construction is asymptotic
  in nature, and the constants are large.

## 5. Viewer sync and files

In the viewer, `pressure-contraction` (Item 165) moves from `pending` to `verified` with difficulty
`0`: a component verdict resting on an audited paper proof, with the caveats of §3 recorded in the
node. Its child `pressure-contraction-separate-primes` (Item 170, `dead`) is unchanged, with a note
that the new construction evades it through H1. The parent `pressure-final-assembly` (Item 162) now
has (C) closed, so its only remaining open child is `pressure-magnitude-bridge` (Item 166), and
inside it `pressure-magnitude-construction` (Item 169). `ATG.json` records the new milestone, the
evidence, the verdicts and the caveats.

* `Item-165.pdf` — the paper result (6 pages).
* `PROBLEM-165-v2.md` — the self-contained second-round statement it answers (deliverable (T)+(V)+(P)).
* `PROBLEM-165.md` — the first-round statement, which produced the MA26 scoped no-go.
* `Item-165-C3.pdf` — the MA26 scoped no-go (Item 170).

---

# MA28 — Item 169: two no-gos for the magnitude bridge (surviving norm, local signed majorization)

**Milestone type:** two external paper results (`Item-169.md` / `Item-169.pdf` and
`Item-169-no-go.tex` / `Item-169-no-go.pdf`, both written against `PROBLEM-169-v2.md`),
independently audited by hand. No Lean formalization is claimed and no Type-II estimate is claimed.
No production module, trusted import list, or platform catalogue was changed. **Item 169 is not
resolved**: the two natural mechanisms for the bridge are refuted, and the remaining routes are
unchanged.

Throughout, on `Ω = {1 ≤ k < N/2 : (k,N) = 1}`,

```latex
F(k)=\sum_{\substack{mn=k\\ m,n>U}} a_m\Lambda(n),\qquad
G(k)=\Lambda(N-k),\qquad
B=\operatorname{supp}G,\qquad
x_k=F(k)G(k),
```

so `T^\times(N)=\sum_{k\in B}x_k`, and `\ell=\log N`.

## 1. Verdict

Two independent no-gos now close the two natural ways of turning the (C) contraction into the
estimate.

* **(N1) The surviving-norm route is refuted.** On a positive proportion of even `N` in every
  sufficiently large dyadic interval, `\lVert F_B\rVert_2\lVert G\rVert_2\ge10^{-7}N\ell^{3/5}`,
  so the Cauchy–Schwarz bound on `supp G` — even with the exact contraction factor
  `e^{P_p(b)}=\lVert F_B\rVert_2/\lVert F\rVert_2` of MA27 — is **larger than `N`**.
* **(N2) The local signed-majorization route is refuted.** For blockwise triangle-inequality bounds
  in which cancellation is permitted only between words linked by a *sparse* relation (distance,
  rank, bounded-degree graphs, affine relations, the small-prime part) and in which **one** joined
  letter per word pair suffices, the majorant optimized over all splittings, all copy numbers and an
  exceptional-pairing budget is `≥ 10^{-12}N\ell^{1/5} ≥ 10^{-4}N` on a positive proportion of even
  `N`. The exceptional budget is *priced*, not forbidden.

Neither result closes Item 169: other representations of the correlation, non-sparse or
target-dependent cancellation rules, a two-object valuation/size argument, and a direct signed
estimate are all outside the refuted classes. The paper states this itself.

## 2. The first no-go: the surviving norm

For `h\ge1`, words `z\in B^h`, `x(z)=\prod_i x_{z_i}`, call two indices **compatible** if
`|k-j|\le10^{-12}\ell` or `s_N(k)=s_N(j)` with `s_N(k)=\prod_{p\le U}p^{v_p(k)}`, and two words
compatible if a permutation pairs their coordinates compatibly. A **splitting** is a family of
weights `w_c(z)\ge0`, `\sum_c w_c(z)=1`, such that whenever `w_c(z)w_c(z')>0` and `x(z)x(z')<0` the
words are compatible; put

```latex
D_h(w)=\left(\sum_c\left|\sum_{z\in B^h}w_c(z)x(z)\right|\right)^{1/h}.
```

> **Theorem.** For every real `X` with `L=\log X\ge10^{40}`, at least `10^{-20}X` even integers
> `X<N\le2X` satisfy, simultaneously for every `h\ge1` and every splitting,
>
> ```latex
> \|F_B\|_2\|G\|_2\;\ge\;10^{-7}N\ell^{3/5},
> \qquad
> D_h(w)\;\ge\;10^{-12}N\ell^{1/5}.
> ```

The proof produces, for each such `N`, a witness set `W_N\subseteq B` with
`|W_N|\ge10^{-11}N\ell^{-9/5}`, every `k\in W_N` of the form `k=mq` with `q>U` and `r=N-k` prime,
`s_N(k)=m` squarefree, `m>U`, `a_m=-1`, `\log q,\log r\ge\ell/2`, and isolation
`B\cap[k-10^{-12}\ell,k+10^{-12}\ell]=\{k\}`. Hence `x_k=-(\log q)(\log r)<0`, and every `j\in B`
with `s_N(j)=m` also has `x_j\le0`. This gives `\lVert F_B\rVert_2^2\ge|W_N|\ell^2/4\ge10^{-12}N\ell^{1/5}`,
`\lVert G\rVert_2^2\ge N\ell/100`, and `D_h(w)^h\ge(\sum_{k\in W_N}|x_k|)^h`.

The witnesses are built from a tree of squarefree products `d=p_1\cdots p_j` with weight
`V(d)=2^j/(d(\log d)^{6/5})`, whose leaves satisfy `\sum2^j/d\ge10^{-10}L^{6/5}`; the growth rule
makes each pair `(e,p_1e)` consecutive among the divisors of `d`, which is what forces
`a_m=-1` for `m=dt` with `t` in a prescribed interval; a pool `k=mq` of size
`K\ge10^{-8}XL^{-4/5}` and a second-moment argument over `N` then give the target count.

**Necessary cancellation.** With `A_N=\sum_{k\in W_N}|x_k|` and
`S_N=\sum_{j\in B\setminus W_N}x_j`, one has `T^\times(N)=S_N-A_N`, so the estimate is *equivalent*
to `S_N=A_N+o(N)` with `A_N\ge10^{-12}N\ell^{1/5}`. This condition cannot serve as the hypothesis of
a conditional reduction.

## 3. The second no-go: local signed majorization

Put `\lambda=1/\log2`, `\delta=1-\lambda+\lambda\log\lambda`,
`H(u)=u^{1+\delta}/(\log u)^{30}`, `J(u)=u^\delta/(\log u)^{35}`, and `A=\log L\ge10^6`.

**The rule.** Two words of opposite product sign may cancel if **one** letter of one is joined to
**one** letter of the other; positions need not agree and every other letter is unrestricted. Letters
are joined if they lie in the same connected component of a graph `G` or have the same `s_N`. The
graph `G` joins distinct `k,j` when `|k-j|\le H(\ell)`, or their ranks in `B` differ by at most
`J(\ell)`, and it may be enlarged by any graph of maximum degree at most `L/A^{12}` and by any list
of at most `H(L)` triples `(a,b,t)` giving edges when `bj=ak+t` and
`\operatorname{rad}\gcd(ak,|t|)\le L^2`. Components are taken before adding the small-prime
relation.

Let `V_h(\tau)` be the minimum unmatched mass when at most `\tau\ge0` units may be paired without
permission.

> **Theorem.** For every fixed choice of the extra relations, at least `10^{-20}X` even `N\in(X,2X]`
> satisfy, simultaneously for every `h\ge1` and every `\tau\ge0`,
>
> ```latex
> V_h(\tau)+\tau\;\ge\;\bigl(10^{-12}N\ell^{1/5}\bigr)^h .
> ```
>
> Moreover `\inf_{h\ge1}V_h(0)^{1/h}=\max\{|T^\times(N)|,M\}`, where `M` is the total mass of the
> letters with no incident edge, and the exact tradeoff is
> `V_h(\tau)=\max\{|T^\times(N)|^h,\ R_h-2\tau\}` with
> `R_h=2\max_{D\perp F}\{p_h^+(D)+p_h^-(F)\}-B_0^h`.

In particular the majorant optimized over splittings, copy numbers and exceptional budgets is
`\ge10^{-12}N\ell^{1/5}\ge10^{-4}N` on those targets, hence not `o(N)`; and a splitting achieving
`D_h\le\varepsilon N` must use at least
`\tau\ge(10^{-12}N\ell^{1/5})^h-(\varepsilon N)^h` of unpermitted pairings.

The proof combines (i) a max-flow/min-cut computation of the exact optimum over fractional
pairings; (ii) an elementary upper sieve and a two-case divisor count whose exponents are balanced by
the choice `\lambda\log2=1`, giving a gain `L^{-\delta}` over the trivial `Q/L` count of possible
neighbours; (iii) a counting argument showing that at least `10^{-20}X` targets retain
`\ge K/(200L)` witnesses that are singletons of `G` and have no opposite sign with the same `s_N`.

## 4. Independent audit

Both arguments were checked line by line. **No error was found.**

* **First no-go.** The prime estimates (`|A(y)-y|\le10`, `\#\{p\in(t,2t]\}\ge t/(10\log t)`, the
  latter via the sharper iterated bound `\psi(x)\le2\log2\,(x+\lceil\log_2x\rceil)`); the leaf-weight
  comparison (`2\int_{1/64}^{1/2}t^{\beta-1}/(1-t)\,dt\ge1.0139>1.01` after the partial-summation
  error `\le1/250`); the consecutive-divisor pairing (the growth rule gives
  `\log p_i>\log(p_1\cdots p_{i-1})`, hence `\log(e'/e)>\log p_1`); the `a_m=-1` computation; the
  pool `K\ge10^{-8}XL^{-4/5}` with unique representation; the two Selberg bounds (pair and
  progression); the `J`-average over the pool (7); the second moment over `N`; and the
  isolation/sign/norm step. A numerical cross-check at `N=10^6` gives
  `\lVert F_B\rVert_2\lVert G\rVert_2\approx3.3N`, consistent with the theorem's qualitative
  content.
* **Second no-go.** The cut formula (4) and its reduction (5) via max-flow/min-cut, and (2) by
  taking roots; the elementary `\theta` bounds; the Euler-product bounds (7)–(8); the truncated
  inclusion–exclusion sieve (9) and the product bound (10); the two-case split of the neighbour
  count, with the exponent balance verified numerically (`\delta=0.086071`, both exponents
  `-1.086\ldots=-1-\delta`); the "few prime factors" mechanism (the involution `d\mapsto pd` forcing
  a squarefree `d\mid w` with `V/p<d\le V`, the conditions (12), the weighted counts with
  `z=\lambda/2`, and the conversion `1\le z^{-\lambda A}z^{\omega(j)}`); the incidence count (13);
  the rank-edge argument, which uses no assertion about primes in individual short intervals; and
  the final obstruction.

## 5. Scope: what is and is not ruled out

* **Ruled out.** (i) Cauchy–Schwarz on `supp G` with the exact contraction factor. (ii) Every
  blockwise triangle-inequality bound whose cancellation rule is a sparse relation of the stated
  type (distance `\le(\log N)^{1.086}`, rank `\le(\log N)^{0.086}`, graphs of maximum degree
  `\le\log X/(\log\log X)^{12}`, at most `(\log X)^{1.086}/(\log\log X)^{30}` affine triples, plus
  the small-prime part), optimized over splittings, copy numbers and an exceptional budget.
* **Not ruled out.** (i) Other representations of the correlation — the character form
  `\sum_\chi\chi(-1)D_\chi\overline{P_\chi}` and the `n`-copy split-power form are not covered by
  either no-go. (ii) Non-sparse relations (degree `\gg\log X`), target-dependent edges, and
  components taken after adding the small-prime relation. (iii) The exceptional-pairing budget,
  which is priced rather than forbidden. (iv) A two-object valuation/size argument, which is not a
  majorization at all. (v) A direct signed estimate, which is the Type-II estimate itself.
* **Not claimed.** No Type-II estimate, and no universal impossibility for the (C1) encoding; the
  second paper states this explicitly.

## 6. Viewer sync and files

In the viewer, `pressure-magnitude-construction` (Item 169) moves from `unstarted` to `pending`: it
is still open, and it now carries two refuted mechanisms with their scope and their quantitative
price. Its difficulty is raised from `1.2` to `1.4`, since the two natural mechanisms are closed and
what remains is a second size input, a different representation, or the estimate itself. No new node
was created at the MA28 milestone; MA29 below records the subsequently requested decomposition into
scoped children. `ATG.json` records the milestone, the evidence, the scope and the difficulty change.

* `Item-169.md` / `Item-169.pdf` — the first no-go (surviving norm and compatible signed blocks).
* `Item-169-no-go.tex` / `Item-169-no-go.pdf` — the second no-go (local signed majorization with
  sparse relations and an exceptional budget).
* `PROBLEM-169-v2.md` — the self-contained second-round statement both papers answer.
* `PROBLEM-169.md` — the first-round statement.
* `Item-165.pdf` — the (C1) contraction whose surviving-norm bridge is refuted here.

---

# MA29 — Item 169 decomposition: an umbrella and four scoped children

**Milestone type:** bookkeeping and problem decomposition only. No new mathematical result, Lean
formalization, Type-II estimate, production module, trusted import list, or platform catalogue change
is claimed. This milestone acts on the scope distinction recorded in MA28: the two refuted mechanisms
are closed, but Item 169 as a whole is not.

## 1. Verdict and new tree

Item 169 is retained as `pressure-magnitude-construction`, relabelled **(M3) Magnitude bridge —
umbrella**, and kept `pending` with difficulty `1.4`. It is no longer treated as one actionable work
item. Its remaining constructive and negative questions are separated by the encoding and interface
to which they apply.

| item | viewer id | status | precise scope |
|---|---|---|---|
| **171** | `pressure-magnitude-surviving-norm` | **dead** | The surviving-norm/Cauchy–Schwarz bridge on `supp G`, with MA27's exact contraction factor, and the compatible signed-block majorants of MA28/N1 |
| **172** | `pressure-magnitude-sparse-majorization` | **dead** | The sparse local signed-majorization class of MA28/N2, including its splittings, copy numbers and priced exceptional-pairing budget |
| **173** | `pressure-magnitude-existing-encoding` | **pending** | A magnitude bridge for the existing normalized MA27 encoding, or a no-go broad enough to close that fixed-encoding interface |
| **174** | `pressure-magnitude-alternative-encoding` | **pending** | A different representation, encoding, or cancellation rule, including the character and `n`-copy forms and non-sparse or target-dependent relations |

Items 171 and 172 are `offPath`, with difficulty `0`. Their `dead` verdicts are component verdicts
based on the independently audited MA28 papers, not Lean verification. Items 173 and 174 each retain
difficulty `1.4`; this is inherited remaining-effort bookkeeping, not a new quantitative estimate.

## 2. The fixed-encoding problem (Item 173)

Item 173 fixes the normalized MA27 encoding and its pressure statement. A positive resolution must
convert that statement into `|T^×(N)| ≤ εN`, uniformly for every `ε > 0` and all sufficiently large
even `N`, while carrying content beyond the pressure alone. The main surviving constructive family
is R2: a second Archimedean size input combined with divisibility/valuation information, with the
**two budgets on two different objects** (O6). Product-formula, exact-wire, embedding-tied, and other
genuinely arithmetic inputs remain admissible only when their precise interface is stated.

A negative resolution must cover the fixed normalized encoding, not merely another named majorant.
The scale-closed no-gos of MA24–MA25, the transport and sparse-weight obstructions of MA21–MA22, and
the two MA28 no-gos are constraints and evidence, but none is a universal impossibility theorem for
Item 173. In particular, the surviving-norm obstruction does not make the MA27 encoding itself dead.

## 3. The alternative-interface problem (Item 174)

Item 174 contains R3 and the cancellation rules outside MA28's sparse class: other representations of
the correlation, the character and `n`-copy split-power forms, non-sparse or target-dependent edges,
and components taken after adding the small-prime relation. A proposal must specify its encoding or
representation, the exact sector identity, its normalization, and the pressure statement it consumes.

It must also say whether it reuses MA27's contraction. If a new strictly contracting comparison is
needed, that is a separate **(C)** dependency: Item 165's verified component verdict supplies MA27's
contraction, not a contraction for an arbitrary replacement encoding. This dependency is recorded in
the node rather than silently assumed.

## 4. Closing rules and the direct estimate

A positive bridge through either Item 173 or Item 174, with all its stated dependencies discharged,
closes Item 169 positively. Closing only Item 173 negatively does **not** close Item 169, because the
alternative-interface route remains. Item 169 becomes `dead` only after a no-go covering its full
stated scope, or after every legitimate route in that scope has been closed.

No child is created for R4, the direct signed estimate. As `PROBLEM-169-v2.md` §5.1 states, that is
the Type-II estimate itself rather than a magnitude-bridge reduction; it remains the target of Item
162 (`pressure-final-assembly`). Likewise, the balance `S_N = A_N + o(N)` is not an admissible
conditional hypothesis.

`ATG.json` is synchronized with this decomposition. Item 169 and its ancestors now cite MA29, and the
four children carry their own evidence, scope, status, and closing conditions.

---

# MA30 — Item 173: independent audit of the parity obstruction for the fixed normalized sector

**Milestone type:** independent audit, by hand and with independent numerical checks, of the external
paper result `Item-173-Parity-Obstruction.tex` / `Item-173-Parity-Obstruction.pdf`, written against
`PROBLEM-173.md`. No new mathematical result, Lean formalization, Type-II estimate, production module,
trusted import list, or platform catalogue change is claimed. **Item 173 is not resolved**: the paper
itself reports a partial resolution, and this milestone only records the verdict of the audit.

Throughout, `Ω = {1 ≤ k < N/2 : (k,N) = 1}`, `G(k) = Λ(N−k)`, `B = supp_Ω G`, `ℓ = log N`, `L = log X`,
`x_k = F(k)G(k)`, and

```latex
F(k)=(\mu_{>U}*\mathbf 1*\Lambda_{>U})(k)
    =\sum_{\substack{mn=k\\ m,n>U}}a_m\Lambda(n),\qquad
\mathcal L_h(u)=\sum_{z\in B^h}u(z)\prod_{i=1}^h x_{z_i},\qquad
\mathcal L_h(1)=(T^\times(N))^h .
```

## 1. Verdict

**The mathematics is correct.** Every step of the argument was checked, and the three cited sources
contain exactly the results attributed to them. One small gap was found in the last section (the
singular-series tail); it is repairable by a standard Euler-product argument which in fact gives a
stronger bound. Two further points are cosmetic. Nothing affects the theorem.

The paper proves, for the test class `V_{N,h}` of its page 2 and outside at most `O(XL^{-H})` even
targets, simultaneously for every `h\ge1` and `0<\kappa\le1`,

```latex
|T^\times(N)|\ll NL^{-H},\qquad
\mathcal R_{N,h}(\kappa):=\sup_{v\in\mathcal V_{N,h}}
   \big|\mathcal L_h(1+\kappa v)\big|^{1/h}
 =\kappa^{1/h}\frac{\mathfrak S(N)}{2}\,N+O(NL^{2-A}),
```

with constants and starting point depending only on the five fixed parameters `η, s, C, A, H`. Hence
every procedure whose final comparison is `|\mathcal L_h(1+\kappa v)|^{1/h}\le B_{N,h}` for every
`v\in\mathcal V_{N,h}` has `B_{N,h}\ge\mathcal R_{N,h}(\kappa)`, and for fixed `\kappa>0` the infimum
over `h` leaves `\ge\mathfrak S(N)N/2-O(NL^{2-A})\gg_\kappa N`. The paper's own verdict table records:
construction **refuted**, conditional reduction **refuted**, no-go **delivered** for the specified
subclass of `PROBLEM-173.md` §6.2(6).

## 2. What was checked, and how

* **Setup.** `F=\mu_{>U}*\mathbf 1*\Lambda_{>U}` reproduces `F(k)=\sum_{mn=k,\,m,n>U}a_m\Lambda(n)` of
  `PROBLEM-173.md` §1.2; `\mathcal L_h(1)=(T^\times(N))^h`; `\varphi(N)^h\mathcal L_h(u)` is the
  pairing of `u` with the sector of `b` at `h\,e_B`. The price paragraph matches §3.3.
* **Identity (10), `F=\mathcal P+Z+J_0`.** Re-derived independently:

```latex
F=(\mu-\mu_U)*\mathbf 1*(\Lambda-\Lambda_U)
  =\Lambda-\Lambda_U-\mu_U*\log+\mu_U*\mathbf 1*\Lambda_U ,
```

  and `\mathcal P+Z=\Lambda_{>U}`, so `J_0` is exactly the remaining two terms (here `\mu*\mathbf 1`
  is the convolution unit, so no `\mathbf 1*\Lambda_U` term occurs). Numerically exact:
  `\max_k|F(k)-(\mathcal P+Z+J_0)(k)|=2.6\cdot10^{-14}` at `N=10^7`.
* **Averaging lemma (5).** Extending the `N`-sum by nonnegativity and substituting `n=N-dt` gives

```latex
\sum_N\|f_N\|_{s,[Y]}^{2^s}
 =Y^{-s-1}\sum_{h\in\mathbb Z^s}
   \Big(\sum_t\Delta_h a_Y(t)\Big)\Big(\sum_n\Delta_{-dh}g(n)\Big),
```

  the second bracket is at most `2XW^{2^s}`, there are at most `(2Y)^s` relevant shifts, and

```latex
\sum_h\Big|\sum_t\Delta_h a_Y(t)\Big|^2
 =Y^{s+2}\|a\|_{s+1,[Y]}^{2^{s+1}}
```

  exactly, because the difference `t'-t` of the two bases becomes an `(s+1)`-st shift. Cauchy–Schwarz
  then gives the constant `2^{s/2+1}`, uniformly in `d`.
* **Reference [1].** Checked against arXiv:2405.12190v3 (Matthiesen–Teräväinen–Wang). Proposition 4.1
  is `\|\mu\|_{U^k[N]}\ll_A(\log N)^{-A}`, and Remark 4.2 states the same for `\lambda`. The paper's
  normalization remark is also correct: [1] divides by `\|\mathbf 1_I\|_{\widetilde U^s}`, and
  `\|\mathbf 1_{[N]}\|_{\widetilde U^2}^4=\tfrac23N^3+\tfrac13N` against the `N^3` of the paper's (2).
* **Norm facts.** The lifting of a box into `\prod\mathbb Z/(s+2)Y_i` is injective on supported cubes
  because `(s+1)Y_i<(s+2)Y_i`; `c_s=(s+2)^{1-(s+1)/2^s}` is `|G|/|B|` times the normalization;
  polynomial phases of degree `<s` cancel in every cube; multiplication by a function of supremum plus
  total variation `V` costs `O(V\log 2Y)`.
* **The bound for `T^\times`.** Grouping `F=\mu_{>U}*h` with `h(d)=\sum_{n\mid d,\,n>U}\Lambda(n)\le\log d`
  is correct, `(dt,N)=1` is automatic when `N-dt` is prime and `dt<N/2`, and the two moving endpoints
  cost one bounded-variation factor. The proper prime powers contribute `O(N^{1/2+o(1)})`.
* **The parity test `r`.** `\mathcal D_{\{1\}}(\rho)\ll NL^{1-K}` follows from complete
  multiplicativity and the interval cutoff `1_{dt<N/2}`. The moment conditions (1) lie in the span of
  (8): for `p>M\ge q` the indicator `1_{p\equiv b\ (q)}` is a combination of characters mod `q`, each
  induced by a primitive one of conductor `\le M`, and `\log p` is affine in `r_j` on each bin. The
  inner products are negligible after expanding the character in at most `q\le M` linear phases. The
  Gram matrix has least eigenvalue `\gg_C1/M`, because each `(bin,\chi)`-block is
  `(\log 2/2M)\cdot H_C` with `H_C` the `(C+1)\times(C+1)` Hilbert matrix. Finally
  `\|w\|_\infty\le O_C(M^4)\max|\langle\rho,\varphi\rangle|` follows from `\|G^{-1}\|\ll_C M` and
  `O_C(M^3)` basis elements.
* **Tensor power and (3).** The box norm factors exactly for products of functions of separate
  coordinates, so `\mathcal D_J(r^{\otimes h})\le\mathcal D_{\{1\}}(r)^{|J|}`.
* **Upper bound for arbitrary joint tests.** Writing
  `J_0(z_i)=\sum_{d_i\le U^2,\,d_i\mid z_i}b_{d_i}(z_i/d_i)` turns the sum over labels into a sum over
  `t_i\in[1,Y_{d_i}]`, which is exactly the object of (3) with `\psi=1`; the `b_{d_i}` are expanded in
  linear phases at cost `O(L^2)` each. Since `f_{\mathbf d,1}` is not a product, this Fourier route —
  not the factorization — is the correct one.
* **Lower bound.** `\mathcal L_1(r)=Q_N+O_K(NL^{-K})`, and

```latex
\mathcal L_h(1\pm\kappa r^{\otimes h})
   =(T^\times)^h\pm\kappa\,\mathcal L_1(r)^h
```

  is correct because the multiplier is `1\pm\kappa\prod_i r(z_i)` (a sum), not
  `\prod_i(1\pm\kappa r(z_i))`. The upper bound in (11) is linearity plus
  `|\mathcal L_h(v)|\le(Q_N+E)^h`; the lower bound is the choice of sign.
* **Circle method and singular series.** The major/minor arc estimates, the `O(XL^{-H})` exceptional
  set and the Euler factors are correct. Reference [2] (Notes 2, Exercise 64) is the Siegel–Walfisz
  theorem; reference [3] (Notes 8, Proposition 18) is the minor-arc estimate, and Exercise 34 there is
  even Goldbach for most `N`.
* **Consequence (12).** The lower bound uses (1) with `b` increased by one and (7)+(9) with saving
  `>K+R`; the upper bound takes `H_0=J_0`, whose Fourier expansion costs `O(L^2)` per divisor.

## 3. Numerical cross-checks (evidence, not proof)

| check | result |
|---|---|
| identity (10) at `N=10^5,2\cdot10^5,10^6,2\cdot10^6,10^7` | `\max|F-(\mathcal P+Z+J_0)|\le2.6\cdot10^{-14}` |
| `\mathcal L_1(\rho)-Q_N` at the same `N` | `-0.12N,\,-0.08N,\,-0.052N,\,-0.047N,\,-0.027N` |
| `Q_N/N` at the same `N` | `0.881,\,0.882,\,0.878,\,0.879,\,0.881` against `\mathfrak S(N)/2=0.6602\cdot\tfrac43=0.8802` |
| inequality (5) at `X=300,\,d=10,\,Y=30` | LHS/RHS `=0.097` (`s=1`), `0.278` (`s=2`) |
| Gram matrix of (8) at `N=10^6,\,M=5,\,C=2` | 6 primitive characters, 90 basis elements, `\lambda_{\min}=2\cdot10^{-4}=0.001/M`, `\lambda_{\max}=0.188` |
| projection at `N=10^6,\,M=5,\,C=2` (moment basis, same span) | `\max|\langle\rho,\varphi\rangle|=0.0019`, `\|w\|_\infty=0.34`, (1) holds to `2.7\cdot10^{-10}`, `|r|\le1`, `\mathcal L_1(r)/Q_N=0.715` |

The last row is the expected behaviour at accessible `N`: `\|w\|_\infty` is `O(1)` there, because
"negligible" in the paper means `O_K(L^{-K})` and `L=13.8`. The construction is nevertheless
mechanically exact.

## 4. Issues found

1. **Singular-series tail (page 8), small gap.** From `|c_q(N)|\le\sum_{d\mid(q,N)}d` the mean over
   `N\in(X,2X]` is at most `\tau(q)+\sigma(q)/X`, so "the mean of `|c_q(N)|` is `\ll\tau(q)`" only
   follows for `q\le X`; for `q\gg X` the term `\sigma(q)/X` is not `\ll\tau(q)`. The conclusion is
   true, uniformly in `N` and without any averaging, from the absolutely convergent Euler product: with
   `a_p=c_p(N)/(p-1)^2`,

```latex
\big|\mathfrak S(N)-\mathfrak S_P(N)\big|
 \ll \sum_{p>z}|a_p|+\frac1P \ll \frac{1}{P\log P},
```

   comparing both the truncated series and the full product with `\prod_{p\le z}(1+a_p)`. This is
   stronger than the `P^{-1/2}` claimed and needs no Markov step. Only this one line needs replacing.
2. **Cosmetic.** The inner-product estimate "`\ll_K ML^{2-K}`, including the factor `\ell` in the
   normalization" should read `ML^{3-K}`. Immaterial, since `K` is arbitrary.
3. **Presentation.** The sentence "Choosing the sign … and applying the upper bound gives (11)"
   compresses two different arguments (upper bound: linearity plus `|\mathcal L_h(v)|\le(Q_N+E)^h`;
   lower bound: the two signs). Both are correct.

## 5. Scope, and what remains open

* **The no-go is interface-relative, as the paper states.** It covers procedures whose final
  comparison holds for every `v\in\mathcal V_{N,h}`, where `\mathcal V_{N,h}` is defined by the moment
  conditions (1) and the divisor-slice Gowers conditions (3) of the paper's page 2. A bridge that uses
  the multiplier's values at individual labels, or a different notion of uniformity, is outside the
  class. The paper says so itself.
* **The almost-all bound for `T^\times` is a genuine positive statement** — an almost-all Type-II
  estimate with a logarithmic saving, resting on [1, Proposition 4.1] — and it is invisible at
  accessible `N`. Over 400 sampled even `N\in[10^6,2\cdot10^6]`, `T^\times/N` has mean `-0.68`,
  standard deviation `0.78`, range `-2.95\ldots0.19`, and only `7.75\%` satisfy
  `|T^\times/N|<0.1`; this agrees with the table of `PROBLEM-173.md` §1.3 and does not contradict the
  theorem, whose threshold is `X\ge\exp(10^{40})` with ineffective constants. Heuristically
  `T^\times/N\approx-\tfrac12\log(N/U^2)\sum_{d\le U}\mu(d)/\varphi(d)`, so the decay is governed by a
  PNT error term. The proof is sound given the cited result; the point is that this component deserves
  its own scrutiny rather than being read off numerics.
* **Not claimed.** No Lean verification of the paper, and no Type-II estimate. Item 173 remains
  `pending`: the paper leaves the unrestricted bridge, a conditional reduction outside its class, and
  a general no-go open.

## 6. Viewer sync and files

`ATG.json` records MA30 in `meta.source`, and Item 173 (`pressure-magnitude-existing-encoding`) now
cites the paper in its milestone, evidence and summary. Its status stays `pending` and its difficulty
stays `1.4`: the closed class is the paper's own formulation, so an audit does not justify a
re-sizing. Following the MA28 precedent, no new node was created; a later decomposition may give the
scoped class `\mathcal V_{N,h}` its own off-path child, as MA29 did for the two MA28 mechanisms.
Items 169, 166 and 162 cite MA30 in their milestones.

* `Item-173-Parity-Obstruction.tex` / `Item-173-Parity-Obstruction.pdf` — the audited paper.
* `PROBLEM-173.md` — the self-contained statement it answers.
* `Item-165.pdf` — the MA27 contraction whose fixed encoding is at issue.

---

# MA31 — Item 173, second round: independent audit of the divisor-index threshold

**Milestone type:** independent audit, by hand, with independent numerical checks and with the two
cited sources fetched and read, of the external paper result `Item-173-v2.md` / `Item-173-v2.pdf`,
written against `PROBLEM-173-v2.md`. No new mathematical result, Lean formalization, Type-II estimate,
production module, trusted import list, or platform catalogue change is claimed. **Item 173 is not
resolved**: the paper delivers a second scoped no-go for the fixed normalized encoding, and the
unrestricted interface remains open.

Throughout, the notation of `PROBLEM-173-v2.md` is used: `N` even in `(X,2X]`, `L=\log X`,
`U=\lfloor N^{1/5}\rfloor`, `F(k)=\sum_{mn=k,\,m,n>U}a_m\Lambda(n)`, `G(k)=\Lambda(N-k)`,
`B=\operatorname{supp}G`, `x_k=F(k)G(k)`,
`\mathcal L_h(u)=\sum_{z\in B^h}u(z)\prod_i x_{z_i}` and `\mathcal L_h(1)=(T^\times(N))^h`.

## 1. Verdict

**The argument is coherent and no fatal error was found.** The paper proves a sharp threshold for the
number of divisor indices a comparison must retain. With `0<\delta<2/5`, `0<\omega<1/100`,
`Z=X^{1/5}`, `P_-=(0.7Z,0.8Z]`, `P_+=(1.3Z,1.6Z]`, `P=P_-\cup P_+`,
`Q=(X^{0.19},X^{0.21}]\setminus P`, `\mathcal B_0=\{n:\exists\,p\in P,\ q\in Q,\ pq\mid n\}` and
`\mathcal S_N=\{k\in B:N-k\ \text{prime},\ k\in\mathcal B_0\}`, the comparison is granted for free the
index set

```latex
\mathcal D_0=\{1\le d\le D:\ d\notin\mathcal B_0,\ 
|\log_X d-3/5|>\omega,\ |\log_X d-4/5|>\omega\}
```

and may add at most `X^{2/5-\delta}` further indices and read at most `XL^{-K}` labels exactly. Then,
outside `O(XL^{-H})` even targets, and simultaneously for every `h\ge1`, every `0<\kappa\le1`, every
admissible `E` and every `\mathcal D\subseteq[1,D]` with
`|\mathcal D\setminus\mathcal D_0|\le X^{2/5-\delta}`,

```latex
\sup_{v}\bigl|\mathcal L_h(1+\kappa v)\bigr|^{1/h}\ \ge\ c_{\delta,\omega}\,\kappa^{1/h}N .
```

There is one admissible one-copy `v_1` for each `N,E,\mathcal D` with
`|\mathcal L_1(v_1)|\ge c_{\delta,\omega}N`, and the two signs of `v_1^{\otimes h}` suffice. With all
indices through `U^2` the same supremum lies between `|T^\times(N)|` and
`|T^\times(N)|+O_s(NL^{2-A})`, so the exponent `2/5` is sharp. The paper's own verdict table records
construction refuted, conditional reduction refuted and no-go delivered, all within this interface,
and its (P) section records that the unrestricted bridge, a conditional reduction outside the class,
and a no-go covering the unrestricted inputs of §6.2 remain open.

## 2. What was checked, and how

* **The two cited sources.** `arXiv:2402.17994` (Leng, Sah, Sawhney), Theorem 1.2, gives degree `s`,
  dimension `\log(1/\delta)^{O_s(1)}` and complexity `\exp(\log(1/\delta)^{O_s(1)})`, matching the
  paper's `T=\exp((\log L)^{O(1)})`. `arXiv:2610.03707v2` (Teräväinen) contains Lemma 3.10 (efficient
  vertical reduction), Definition 4.1 (Type I sums `\alpha*\beta` with `\alpha` supported on `[1,A_I]`
  and `\beta` of bounded variation), Proposition 4.3 (range alternative `H\le\mathcal R A_I`, or step
  descent `g=\varepsilon g_*\gamma`) and Proposition 7.1. The paper's use matches these statements,
  including that `R_d=a'*1` is a Type I sum with `A_I=YX^{-\omega/3}` and that the range alternative
  reads `x\le TYX^{-\omega/3}`.
* **Identity (6)** for `F`, by hand and numerically.
* **Equation (9)**, the reflection/averaging step: the powers of `Y` cancel exactly, as in the audited
  round-one argument.
* **The `(a,b)` classification of §6**: every contributing pair is `(p,q)` or `(qt,p)`.
* **The bookkeeping of (11)**: at `N=10^8` the `W(d)`-part of the slice sum equals `S_{11}` exactly,
  and the prime-power term is zero.
* **The counting of §8–§9 at the paper's threshold**: the number of pairs `pq`, about
  `2.5\rho X^{2/5-2\rho}/L`, exceeds the budget `X^{2/5-\delta}`, so the witness survives the
  deletion, and `|E'|\le 2XL^{-K}` is valid there.

## 3. Numerical cross-checks (evidence, not proof)

| check | result |
|---|---|
| identity (6) at `N=10^7` | `\max_k\lvert F_{\rm def}-F_{(6)}\rvert=3.1\cdot10^{-14}` over `1\,784\,882` nonzero entries |
| families with `W(ab)\ne0`, `\Lambda(b)\ne0`, `\mu(a)\ne0` at `N=10^8` | `4`, all of the form `(p,q)` or `(qt,p)` |
| `W(d)`-part of the slice sum against `S_{11}` at `N=10^8` | `-665\,780.2` against `-665\,780.2` |
| `\lvert\mathcal S_N\rvert` at `N=10^8` | `30\,262` measured, `32\,610` from `(N/2)(\sum_p\frac1{p-1})(\sum_q\frac1{q-1})/L`, against `X/L^2=294\,706` |
| `\sum_{t\le y}\mu(t)/\varphi(t)` at `y=10^6` | `3.1\cdot10^{-4}`; its primitive `\int_1^y(\sum_{t\le u})\,\mathrm du/u` stays near `0.24` |

## 4. Issues found

1. **Group size in the proof of (5), repairable.** The cyclic group is taken "of size between `4Y_d`
   and `8Y_d`", while identifying the group cube sum with the integer box norm needs a size above
   `(s+1)Y_d`. For `s\ge3` the size should be at least `(s+2)Y_d`, as in the round-one paper. The
   Fourier `\ell^1` bound is unchanged.
2. **The crux is sketched.** Equation (7), the Gowers uniformity of `R_d(t)=W(dt)-W(d)` for regular
   `d`, is the decisive step, and its descent is only sketched. The cited tools have the required
   form, but the descent itself was not re-derived line by line.
3. **Numerics cannot test the mechanism.** At `N=10^8` the intervals hold one to three primes, `Q_+`
   is empty so the weights cannot be balanced, and the paper's savings `X^{-\omega/3}\approx0.94`,
   `X^{-0.18}` and `L^{-B'}` are vacuous. A direct check there gives `S_{\rm direct}=+412\,421`
   against `S_{11}=-665\,780`; the diagnostic shows the whole gap is the `R_d` term (for example
   `d=29` contributes `+789\,119`, since `R_{29}(t)=\mathbf 1_{37\mid t}`). This neither supports nor
   contradicts the paper, whose threshold is `X\ge\exp(10^{40})`.

## 5. Scope, and what remains open

* **What is closed.** A second subclass of the admissible inputs of §6.2(6) for the fixed normalized
  encoding: comparisons whose final bound must hold for every multiplier supported on
  `(\mathcal S_N\setminus E)^h` and satisfying the moments (1) and the box conditions over
  `\mathcal D^J`, with `\mathcal D_0` granted for free, at most `X^{2/5-\delta}` further indices and
  at most `XL^{-K}` exactly read labels. Adaptive exact readings are covered by the paper's adversary
  argument, and a conditional premise shared across the admitted multipliers is covered by its
  corollary.
* **The structural fact.** The exponent `2/5` is the threshold for the number of divisor indices: the
  `\mathcal B_0`-indices below `U^2` are exactly the ones whose omission costs the comparison `cN`.
* **What is not closed.** The paper's own (P) list: the uniform estimate for `T^\times(N)` including
  the exceptional targets of the round-one almost-all set; an unrestricted bridge or a conditional
  reduction meeting N1–N5, which may exploit the specific all-ones multiplier or information
  distinguishing it from the two witnesses; and a no-go covering the unrestricted inputs of §6.2,
  since the results do not restrict arithmetic data used outside the comparison requirement. Even
  inside the tested interface, the optimal logarithmic cost at the exponent `2/5` is undetermined.
* **Not claimed.** No Lean verification of the paper, and no Type-II estimate. Item 173 remains
  `pending`.

## 6. Viewer sync and files

`ATG.json` records MA31 in `meta.source`, and Item 173 (`pressure-magnitude-existing-encoding`) now
carries its closed classes as dead off-path children: Item 175 `pressure-magnitude-uniform-tests` for
the round-one class `\mathcal V_{N,h}` (MA30) and Item 176 `pressure-magnitude-divisor-threshold` for
the class closed here. The parent's status stays `pending` and its difficulty stays `1.4`: the two
audits do not justify a re-sizing. Items 169, 166 and 162 cite MA31 in their milestones.

* `Item-173-v2.md` / `Item-173-v2.pdf` — the audited paper.
* `PROBLEM-173-v2.md` — the self-contained statement it answers.
* `PROBLEM-173.md` and `Item-173-Parity-Obstruction.tex` / `.pdf` — the first round (MA30).
* `Item-165.pdf` — the MA27 contraction whose fixed encoding is at issue.

---

# MA32 — Item 173, third round: independent audit of the polynomial-extraction obstruction

**Milestone type:** independent audit, by hand, of the external paper result
`Item-173-Obstruction.tex` / `Item-173-Obstruction.pdf`, written against `PROBLEM-173-v3.md`. No new
mathematical result, Lean formalization, Type-II estimate, production module, trusted import list, or
platform catalogue change is claimed. **Item 173 is not resolved**: the paper delivers a third scoped
no-go, the first one that applies to the actual all-ones input, and the unrestricted interface remains
open.

The paper attaches a formal variable `z_p` to each prime `p<N`, splits them into
`x=(z_p)_{p\le N/2}` and `y=(z_p)_{N/2<p<N}`, and writes the sector as

```latex
\mathcal P_N(x,y)=\sum_{k\in B}\Lambda_z(N-k)
  \sum_{\substack{mn=k\\ m,n>U}}a_m\Lambda_z(n),
\qquad \Lambda_z(p^i)=z_p\log p ,
```

so that `\mathcal P_N(\mathbf 1,\mathbf 1)^h` is the sector sum at `h\,e_B` divided by
`\varphi(N)^h`. A certificate is an identity `\mathcal P_N^h=H+A+\sum_{j=1}^g f_jB_j+J` with
`\Pi H=0`, `\operatorname{rank}(\Pi A)\le R`, each `f_j` homogeneous of positive degree in one set of
variables, and a remainder paid by the projective tensor norm `\Gamma(J)` of the paper's (3).

## 1. Verdict

**The argument is coherent and no error was found.** With
`D_N=\pi(N/(2U))\sim\frac58 N^{4/5}/\log N` and
`s_h(R)=\min\{t:\binom{t+h-1}{h}\ge R\}`, the paper proves that outside `O_\delta(X^{4/5}L^4)` even
targets, for a set `\mathcal C\subseteq B\setminus\mathcal S_N` of size `\asymp_\delta X/L^2`, and
simultaneously for every `|E|\le c_\delta X/L^2`, every `h\ge1` and every identity of the stated form,

```latex
g+s_h(R)\le(1-\delta)D_N
\quad\Longrightarrow\quad
\Gamma(J)^{1/h}\ge c_\delta N .
```

At the threshold an exact identity with `J=0` exists, so the threshold is sharp for algebraic
extraction. The paper's verdict table records construction refuted, conditional reduction refuted and
no-go delivered for certificates of this form, and its (P) section records three remaining
obligations.

## 2. What was checked, and how

* **Mean square (5).** The Dirichlet-approximation argument for `T_q`, the cases `b'=1` and `b'>1`,
  the geometric-sum bound `\sum_{1\le j\le b'/2}\min(M,b'/j)^2\ll b'M` (or `b'^2` when `b'\le M`),
  the large-`d` part and the Minkowski step.
* **Parseval step (6)** and the **sieve lower bound (7)**: the PNT in fixed progressions for
  `p\le W`, the Brun–Titchmarsh step for `W<p\le X^{1/4}`, and the count of multiples of `p^2` above
  `X^{1/4}`.
* **Counting (8)**: the discarding bound `O_\delta(X^{4/5}L^4)` follows from (6), (7) and
  `D_N\asymp Y/L`.
* **The diagonal block**: disjointness of the labels for distinct `q`,
  `\mathcal C\cap\mathcal S_N=\varnothing`, `a_{m_r}=\mu(m_r)` for `U<m_r<2U`, and the coefficient
  `c_{ir}=\mu(m_r)\log q_i\log r`.
* **The substitution (9)**: the left side becomes `w^h(\sum_i u_iv_i)^h`; `H` is killed, the rank
  does not increase, and each factor still divides its projected product.
* **Quotient dimensions (10)–(12)**: the Hilbert-function bound for `S/(F_1,\ldots,F_g)`, the
  genericity argument, and `R\le b_h(s)\le (s/t)H_h`.
* **Bad monomials (13) and the factorial bound (14)**: the level-`k` loss
  `\binom{d}{m_k}\rho^{j_km_k}\le((e/M_0)\rho^{j_k/2})^{m_k}` and the estimate
  `\alpha!\le(C_\delta B_*)^h` for good indices, including the `h\log B_*` bookkeeping.
* **Trace estimate (15)** and the return to (3) through
  `\|U_0V_0^{\mathsf T}\|_*\le\|U_0\|_{\rm HS}\|V_0\|_{\rm HS}` and Parseval on the unit torus.
* **Sharpness**: the `(1,1)` part of `\mathcal P_N` is `\sum_{p\le N/(2U)}x_pL_p(y)`, which is where
  `D_N` comes from, and the multinomial expansion of the remaining `h`-th power has at most
  `b_h(D_N-g)` separated terms.

No numerical check was run: the paper uses none, and its threshold is `X\ge\exp(10^{40})`.

## 3. Issues found

1. **`qI` must be the interval `(qaZ,qbZ]`.** With `l_q(k)=q^{-1}\mathbf 1_{k\in qI}\mu^2(k)` read
   as supported on the multiples of `q`, one has `f_q=q\,l_q`, hence
   `\widehat f_q-\widehat l_q=((q-1)/q)\widehat f_q`, and (5) is false at `\alpha=0`:
   `\sum_q|\widehat f_q(0)|^2\asymp|\mathcal Q|(0.6|I|)^2\gg YZL^2`. The rest of the paper — the
   interval-sum comparison, "`|qI|` is real length", the change of variable in the `b'=1` case — uses
   the interval reading, so this is a notational ambiguity rather than a gap.
2. **The local density in (7).** It is written `\prod_{p\le W,\ p\nmid N}(1-1/(p(p-1)))`; the exact
   density for `p\nmid N` is `\prod(1-1/(p^2-1))`. The written product is smaller, hence a valid lower
   bound, and both are bounded below by a positive absolute constant, so (7) is unaffected.
3. **Sources.** The two references are lecture notes (Sutherland for the PNT in fixed progressions,
   Ramaré for the Montgomery–Vaughan Brun–Titchmarsh bound). Both results are standard, but the
   citations are not archival.

## 4. Scope, and what remains open

* **What is closed.** A third subclass of the admissible inputs of §6.2(6) for the fixed normalized
  encoding, and the first one that applies to the actual all-ones input: certificates that record the
  proof's use of the prime logarithms as a formal polynomial identity, extract `g` homogeneous
  factors and a rank-`R` separated part, and pay for the remainder by the projective tensor norm of
  (3). The paper states that this covers uses of §6.2(1), (2) and (5) that end in an identity of this
  type, and that the round-two witnesses are absorbed: all words with a coordinate in
  `\mathcal S_N` can go into `H` with their true values available.
* **The structural fact.** The threshold `D_N\sim\frac58 N^{4/5}/\log N` is sharp for algebraic
  extraction: below it the remainder charge is at least `c_\delta N` after the `h`-th root, uniformly
  in `h`, and at it an exact identity with `J=0` exists.
* **What is not closed.** The paper's own (P) list: the unrestricted construction, since the matching
  identity supplies no signed estimate and the exceptional targets remain; a conditional reduction
  meeting N1–N5 outside this class; and an unrestricted no-go, since identities with more factors,
  cancellation between `J` and the extracted part, and methods that operate directly on the numerical
  values without a formal identity are open.
* **A limit of the no-go programme.** The paper records that the allowed data determine the scalar to
  arbitrary precision, so a lower bound for all sound numerical upper bounds would have to address the
  actual size of `T^\times(N)`. Interface-relative no-gos are therefore the only kind this programme
  can produce.
* **Not claimed.** No Lean verification of the paper, and no Type-II estimate. Item 173 remains
  `pending`.

## 5. Viewer sync and files

`ATG.json` records MA32 in `meta.source`, and adds the dead off-path child Item 177
`pressure-magnitude-polynomial-extraction` under Item 173, whose status stays `pending` and whose
difficulty stays `1.4`. Items 169, 166 and 162 cite MA32 in their milestones.

* `Item-173-Obstruction.tex` / `Item-173-Obstruction.pdf` — the audited paper.
* `PROBLEM-173-v3.md` — the self-contained statement it answers.
* `PROBLEM-173-v2.md` and `Item-173-v2.md` / `.pdf` — the second round (MA31).

---

# MA33 — Item 173, fourth round: independent audit of the adaptive-certificate obstruction

**Milestone type:** independent audit, by hand, with independent numerical checks, of the external
paper result `Item-173-adaptive-certificates.md` / `Item-173-adaptive-certificates.pdf`, written
against `PROBLEM-173-v4.md`. No new mathematical result, Lean formalization, Type-II estimate,
production module, trusted import list, or platform catalogue change is claimed. **Item 173 is not
resolved**: the paper delivers a fourth scoped no-go, and the unrestricted interface remains open.

The paper keeps the fixed price, array, kernel and score of `PROBLEM-173-v4.md` §3, puts
`S=T^\times(N)`, `U=\lfloor N^{1/5}\rfloor`, `D=D_N=\pi(N/(2U))`, and expands the one-copy sector
value into the real table

```latex
M_{qr}=(\log q)(\log r)
 \sum_{\substack{i,l\ge1,\ m>U,\ q^i>U\\ k=mq^i\in\Omega,\ N-k=r^l}}a_m ,
\qquad \sum_{q,r}M_{qr}=S ,
```

indexed by primes `q\le N/(2U)` and `r<N`. For `h=tj` it collects `M^{\otimes t}` by the multisets of
row and column primes into `M^{[t]}` and keeps the rectangle `C` on all multisets of size `t` from
`d=\lfloor(1-\delta)D\rfloor` chosen rows `q>\sqrt N` and all multisets of size `t` from disjoint
column sets `R_q\subset(N/2,N)`, so that `C` has `m=b_t(d)=\binom{d+t-1}{t}` rows. A certificate writes

```latex
S^h=\sum_{i=1}^{j}\binom ji A^iP_*^{\,j-i}+\Phi(\mathbf1,\mathbf1),
\qquad
\Phi(x,y)=P(x,y)^j,\quad
P(x,y)=c+u^Tx+v^Ty+x^T(C+K)y ,
```

with real test weights in `[1-\rho,1]`, a real `K` of rank at most `R`, and evaluates
`\Phi(\mathbf1,\mathbf1)` through a two-party protocol: one party sees `x`, the other `y`; the public
data and the previous messages fix the speaker, message type and stopping rule; each message depends
only on the speaker's input; the terminal approximation is `L_\tau(x)+H_\tau(y)`. The two rules are a
continuous transcript with `g` slots, or at most `g` exact affine real messages and `b` bits per path,
a bit being any Borel yes-or-no test. The charge is

```latex
\mathcal E=\tfrac14\sup\bigl\{|\Delta\Phi|:\ \text{all four corners have the same transcript}\bigr\}.
```

## 1. Verdict

**The argument is coherent and no error was found.** With `k=m-R-g\ge\delta m`, the paper proves that
outside `O_\delta(X^{4/5}L^4)` even targets, and simultaneously for every `t,j,\rho` and every choice
of `c,u,v,K` and of the protocol,

```latex
B_N\ \ge\ \mathcal E^{1/h}\ \ge\
c_\delta N\rho^{2/t}\,2^{-b/[h(k-\mathbf1_{j>1})]} ,
```

with `b=0` under the continuous rule, and matches it from above on the selected submatrix by
`E_0^{1/h}\le C_\delta N\rho^{2/t}2^{-b/(hk)}`, so that at `t=1` the threshold of `(1-o(1))D_N` real
messages is asymptotically sharp for the approximation. With `R+g\ge m` zero error is possible under
either rule. For affine messages alone there is a local version `\mathcal E_*`, on the two-sided box
`[1-\rho,1+\rho]` and over rectangles having `(\mathbf1,\mathbf1)` as a corner, which satisfies the
same bound with `b=0`. For fixed `C_0,C_1` the charge stays `\gg_{\delta,C_0,C_1}N` when
`\rho\ge e^{-C_0t}` and `b\le C_1hm`, so inside this interface the error cost alone prevents a
uniform `o(N)` bound. The paper's own verdict table records construction refuted, conditional
reduction refuted and no-go delivered, all within this interface, and its (P) section records the
remaining obligations.

## 2. What was checked, and how

* **The table and the sector identity.** `\sum_{q,r}M_{qr}=S` follows from
  `F(k)=\sum_{mq^i=k}a_m\log q` and `G(k)=\sum_{r^l=N-k}\log r`. At degree `h\,e_B` every factor has
  degree `e_B`, since the `e_A` are free on distinct nonempty `A\subseteq B`, so the sector sum is
  `\varphi(N)^hS^h`, as `PROBLEM-173-v4.md` §2.3 and §3.1 require.
* **The prime rows (§4).** The reduction to §4.9 at one copy is correct: the removed rows go into `A`
  with `s_1` the identity, the columns killed by the projection go into `H`, and the monomial-wise
  factorization with factors `\sqrt{|z|}` gives
  `\Gamma(J)\le\sum_{q\ \mathrm{remaining}}w_q\le D\,w=aN/2` against the quoted lower bound `aN`. Each
  surviving column has one nonzero entry among the rows `q>\sqrt N`, the entry is
  `(\log q)(\log r)a_{(N-r)/q}=o(w)`, and the greedy selection gives `w\le w'_q\le2w` with disjoint
  `R_q`. This is the only invocation of a polynomial certificate in the paper.
* **Row masses and the geometric mean (§5).** `(6)` is correct. The generating function gives
  `\mathbb E\sum_i\alpha_i^2=t+2t(t-1)/(d+1)`, and `(7)` follows because the ratio is a `t`-th power,
  so `\log^+(C_\delta X)^t=t\log^+(C_\delta X)\le tC_\delta X`. `(8)` follows from `(7)` together with
  Cauchy–Binet, which makes `\det(D_*|_V)` a convex combination of products of `s` diagonal entries.
* **The constant-sign region (§6).** The signed column substitution turns the cross term into
  `\kappa p^T(D_*+KS)z` with `\operatorname{rank}KS\le R`; the vertex of `[−1,1]^m\cap\ker J` has at
  least `m-R` saturated coordinates, giving `M_0\ge\kappa(c_\delta N)^t`; and `2(1-\theta)^2-1>1/2`
  at `\theta=1/16`, which is what makes `(11)` valid for even `j`.
* **The continuous rule (§7).** The odd map `v:S^n\to[-1,1]^m` with `m-n` saturated coordinates
  exists, and Borsuk–Ulam applied to `(\tau(v,v),J_2v,\ell_1(v),\ell_2(v))\in\mathbb R^{g+R+2}` gives
  four corners `(\pm w_1,\pm w_1)` in one transcript, so `4\mathcal E\ge 4j(M_0/2)^{j-1}D_0`.
* **The affine-and-binary rule (§8–§9).** The Gaussian slicing is legitimate: a level of the
  functional with conditional measure at least the original always exists, a bit costs a factor `1/2`,
  and the common direction dimension drops by at most `R+g`, plus one for the `j>1` anchor slice.
  `(D_*|_V)H_2\subset T_0H_1^\circ` uses the symmetry of `H_2` and the extension of `(12)` to the
  convex hulls.
* **The volume product bound (§9–§10).** `|H|\,|H^\circ|\le|B_2^s|^2\le(2\pi e/s)^s` is the symmetric
  Blaschke–Santaló inequality, and the paper's proof is a valid symmetrization argument: centering
  the chords preserves the volume and the ball inclusions and does not decrease the polar volume,
  while the second moment is strictly decreased unless the chords are already centered, so the
  minimizer is a ball. There is no circularity, because `H` itself lies in the minimized class.
* **The upper construction (§10)** and **the actual-path version (§11)** were re-derived, including
  the two-sided box, the frozen affine path and the full-table corollary.
* **Uniformity in `t` and `j`.** The only `j`-dependent factor in the chain is
  `(\theta^2j2^{-(j-1)}/8)^{1/(tj)}\ge2^{-11}`, so one choice of rows works for every `t,j,\rho`, as
  the theorem states.

Independent numerical checks, on small instances outside the paper's threshold: each column of `C`
has exactly one nonzero row, and `(6)` and `\sum_\alpha\lambda_\alpha=(\sum_iw'_i)^t` hold exactly;
`(7)` holds with room to spare (`\sum\log^+=4.7\cdot10^5` against `C_\delta tm=1.7\cdot10^7` at
`d=140`, `t=3`); `\det(D_*|_V)^{1/s}` over random subspaces stays above the geometric mean of the
`s` smallest diagonal entries, as Cauchy–Binet predicts; `|H|\,|H^\circ|\le\pi^2` and
`|(H')^\circ|\ge|H^\circ|` hold for chord-centering on five planar test bodies; the transcript set of
an adaptive protocol is an exact product set on `40\,000` sampled pairs; and the slicing rule
increases the conditional measure at the optimal level.

## 3. Issues found

1. **The row-mass derivation in §5 is stated loosely.** The number of ordered tuples contributing to
   a column `\beta` is `t!/\prod_r\beta_r!`, not `t!/\prod_i\alpha_i!`; the row-sum identity `(6)`
   then follows by the multinomial theorem. The formula as printed is correct.
2. **The constant in `(7)\Rightarrow(8)`.** The paper states the conclusion without the constant. The
   average log-deficit per row is at most `2C_\delta t/\delta`, so the constant is
   `c_\delta=e^{-2C_\delta/\delta}`; it is positive and uniform in `t`, and nothing else depends on it.
3. **The upper-bound difference estimate in §10** uses
   `\max_\alpha|\widehat x_\alpha-x_\alpha|\le a_12^{-\lfloor b/k\rfloor}` together with
   `\sum_\alpha\lambda_\alpha\le(C_\delta N)^t`, rather than a sum over rows. The bound as printed is
   correct.
4. **Standard results are sketched.** Borsuk–Ulam, Brunn–Minkowski and the existence of the minimizer
   in §10 are given as sketches. All three are standard, so this is a presentation matter.
5. **The arithmetic input is imported.** The only arithmetic starting point is §4.9 at one copy with
   gap `\delta/2`, that is the third-round theorem audited in MA32, which is itself paper-level.

## 4. Scope, and what remains open

* **What is closed.** A fourth subclass of the admissible inputs of §6.2(6) for the fixed normalized
  encoding: certificates that write the sector identity in the form above, with a rank-`R` correction,
  and pay separately for the numerical error of `\Phi(\mathbf1,\mathbf1)` obtained through an
  adaptive protocol with `g` real messages and `b` bits. On the paper's own reading this covers
  proofs that estimate the error of a separated approximation, and it needs neither an identity in
  prime-logarithm variables nor a projective norm bound on a residual.
* **The structural fact.** At fixed radius the one-copy threshold is asymptotically sharp for the
  approximation: `(1-o(1))D_N` real messages are necessary for an `o(N)` error charge under the
  continuous rule with no rank correction, and `D_N` coordinates suffice. A fixed fractional shortfall
  in real messages still costs `\gg N` after the `h`-th root when the number of bits per row per copy
  is bounded.
* **What is not closed.** The paper's own (P) list: the signed part of the identity still needs a
  uniform estimate even at zero approximation error; a proof may charge only a central error, cancel
  the error against the signed part, use other information rules, or avoid these approximations
  entirely; and the actual-path version excludes bits, because a bit may isolate
  `(\mathbf1,\mathbf1)` in a singleton leaf. The uniform estimate for `T^\times(N)` including the
  exceptional targets, an unrestricted bridge, and a conditional reduction meeting N1–N5 remain open.
* **A limit of the no-go programme.** The paper records again that the allowed data determine the
  scalar to arbitrary precision, so interface-relative no-gos are the only kind this programme can
  produce.
* **Round accounting.** Rounds one to four close the subclasses recorded as Items 175, 176, 177 and
  178. All four are interface-relative, and none of them touches §6.2(1)–(5), the constructive route,
  or a conditional reduction outside these classes. Item 173 therefore stays `pending`.
* **Not claimed.** No Lean verification of the paper, and no Type-II estimate.

## 5. Viewer sync and files

`ATG.json` records MA33 in `meta.source`, and adds the dead off-path child Item 178
`pressure-magnitude-adaptive-certificates` under Item 173, whose status stays `pending` and whose
difficulty stays `1.4`. Items 169, 166 and 162 cite MA33 in their milestones.

* `Item-173-adaptive-certificates.md` / `Item-173-adaptive-certificates.pdf` — the audited paper.
* `PROBLEM-173-v4.md` — the self-contained statement it answers.
* `Item-173-Obstruction.tex` / `Item-173-Obstruction.pdf` — the third round (MA32), whose §4.9 is the
  paper's only arithmetic input.
* `PROBLEM-173-v3.md`, `PROBLEM-173-v2.md` and `Item-173-v2.md` / `.pdf` — the second round (MA31).

---

# MA34 — Hypothesis C route: pointer to `Hypo-C/ATG.md`

**Milestone type:** pointer. The Hypothesis C route is logged in `Hypo-C/ATG.md` under the
**MC1–MC100** series, and its claims, checks and corrections live there. No new mathematical result,
Lean formalization, Type-II estimate, production module, trusted import list, or platform catalogue
change is claimed. **Hypothesis C is not resolved.**

* `Hypo-C/ATG.md` — the Hypothesis C milestone log: MC1 (independent audit of the note) and MC2
  (correction: the omitted diagonal term is negative semidefinite, so the route survives).
* `Hypo-C/AUDIT.md` — the audit record, kept in step with that log.
* `Hypo-C/Hypothesis-C.tex` / `Hypo-C/Hypothesis-C.pdf` — the audited note.
* `Hypo-C/ATG.json` — the note's own topic map.
* `Hypo-C.md` — the brief.

---

# MA35 — Item 173, fifth round: independent audit of the moment-threshold obstruction

**Milestone type:** independent audit, by hand, with independent numerical checks, of the external
paper `Item-173-v5.tex` / `Item-173-v5.pdf`, written against `PROBLEM-173-v5.md`. No new mathematical
result, Lean formalization, Type-II estimate, production module, trusted import list, or platform
catalogue change is claimed. **Item 173 is not resolved**: the paper delivers a fifth scoped no-go,
and the unrestricted interface remains open.

## 1. What the paper proves

The fifth round keeps the fixed price, array, kernel and score of `PROBLEM-173-v5.md` §3 and the
one-copy table of §4.10, but replaces the fourth round's supremum charge by a **moment** charge and
lets the certificate combine all signed terms before paying. At each terminal transcript `τ` the
residual is

```latex
Z(x,y)=\bigl(\rho^2x^{T}(W+K_\tau)y\bigr)^j
 +Q_\tau(x,y)+\sum_{i=1}^{r}f_{\tau i}(x)g_{\tau i}(y),
```

with `rank K_τ ≤ R`, `Q_τ` any polynomial of total degree at most `2j−1`, and arbitrary measurable
separated factors; the certificate pays `B_N ≥ ‖Z‖_p^{1/h}`. With `D_N=π(N/(2U))`,
`d=⌊(1−δ)D_N⌋`, `m=b_t(d)` rows, `k=m−R−g ≥ δm` and `r ≤ (1−δ)b_j(k)`, the theorem gives,
simultaneously for every `t,j,ρ`, every `1 ≤ p < ∞` and all budgets, outside `O_δ(X^{4/5}L^4)` even
`N ∈ (X,2X]` and for every set `E` of at most `c_δ X/L^2` extra labels,

```latex
\frac{\mathcal Q_p}{N}\ \ge\
 c\,\rho^{2/t}2^{-Cb/(tk)}
 \min\{u^{a_p/t},\,v^{1/(2t(j-1))}\},
\qquad
\frac{\mathcal Q_p}{N}\ \le\
 C\,\rho^{2/t}2^{-b/(tk)}
 \min\{u^{1/(2t)},\,v^{1/(2tj)}\},
```

with `u=min{1,jp/k}`, `v=min{1,k/(r+1)}`, `a_p=1` for `p<2` and `a_p=1/2` for `p ≥ 2`. Consequently
`c ξ^{C'} ≤ 𝒬_p/N ≤ C ξ` for `ξ` the right side of the upper bound without `C` and `C' ≥ 2`, so
`𝒬_p = o(N)` exactly when `ξ = o(1)`; and under `ρ ≥ e^{−At}`, `b ≤ Atk`, `jp ≥ ke^{−At}`,
`r+1 ≤ ke^{Atj}` the charge is `≫_{δ,A} N`. The one-copy consequence is
`𝒬_p ≍ N min{1,√(p/k)}` for `2 ≤ p < ∞`, so the obstruction sets in at moment order comparable to
`k` and a root-mean-square charge alone can be small.

## 2. What was checked

All of the following were re-derived and found correct.

* **The arithmetic input.** The private-column selection of §4.10 (audited in MA32) supplies
  `q_i > √N` and disjoint prime sets `r > N/2` with `N−r ∉ 𝒮_N ∪ E`, of absolute row masses
  `w_i ≍_δ N/d`. The entry bound `O(N^{1/8}log²N) = o(N/d)` follows from the stated divisor estimate
  `τ(n) ≪ n^{1/4}`, whose proof (`a+1 ≤ p^{a/4}` for `p ≥ 16`, plus finite suprema) is correct.
* **(5).** `λ_α = (t!/∏_i α_i!)∏_i w_i^{α_i}` and `Σ_α λ_α = (Σ_i w_i)^t`.
* **(6).** For the first inequality, `t ≤ d` gives `m·t!·d^{−t} = ∏_{i<t}(1+i/d) ≤ 2^t`, and `t > d`
  gives the multinomial probability at most one together with `m ≤ 2^{d+t} ≤ 4^t`, hence
  `max_α λ_α ≤ (4CN)^t/m`. The determinant half is the imported row estimate.
* **Transcript slicing and (7).** The codimension cost is at most `g+R`, the sections `A,B ⊂ V` lie
  in the ball of radius `√m`, and the records violating (7) have measure at most
  `2^{b+1}·2^{−2m}·e^{−Cm}2^{−b}·e^{2m}π^{q/2} = 2(e^{2−C}π/4)^m < 1/4` for large `C`.
* **(8), the technical heart.** The identity `Σ_{|α|=a}(a!/α!)E[z^{2α}] = E‖z‖^{2a}` (multinomial)
  is what makes the arithmetic-geometric-mean step give `l_a ≤ C_δ a`; the log-potential inequality
  `∫f log|s−a| ≥ 2h(f) − 2∫s²f − C` is applied conditionally along the lexicographic order; the
  entropy step `Σ_i h_i = log|A|` is the chain rule; and
  `|det Z_A|^{1/B_D} = G_D e^{l_D}` is consistent with the normalized columns.
* **(9).** `T_D = ρ^{2D}Z_A Sym^D(W_V)Z_B^T`, the eigenvalue geometric mean `det(W_V)^{D/k}`, and
  the step `B_D·min(D,k)^D ≥ k^D ≥ (δm)^D`, which converts the `m^{−D}` from (6) into `B_D^{−1}`
  at an `e^{−C_δ D}` loss.
* **(10) and (11).** The singular-value discarding is correct: the Jensen step
  `Σ log(1+σ̃_i) ≤ B_D log(1+e^{C_δ tD})` with `σ̃ = σB_D/A_0^D` is exactly what removes the
  `log B_D` factor that a crude `σ_1` bound would leave. The Hilbert-Schmidt norm is then at least
  `√s` times the geometric mean, and the operator norm at least the geometric mean.
* **§6, the rank loss for `j ≥ 2`.** The degree bookkeeping `s_u = ju + ⌈(l−u)_+/2⌉` and the bound
  `4Σ_u b_u(r)θ^{s_u} ≤ 4M^{−l}(1−Mθ^j)^{−r} ≤ 4·16^{−n}e^{n/2} < 1/2` with `M = 256`.
* **§7.** The moment-generating bound `exp(s²ρ⁴Σλ_α²/2)`, the scale `C_δ^{2t}A_0²/m` from (5)-(6), and
  `‖H‖_{2D} ≤ C_δ^t A_0 √(min(1,D/m))`.
* **The criterion.** With `C' = 2`, `u^{a_p/t} ≥ u^{C'/(2t)}` and `v^{1/(2t(j−1))} ≥ v^{C'/(2tj)}`
  because `j/(j−1) ≤ 2` for `j ≥ 2`; the `ρ` and `2^{−b/(tk)}` factors are monotone in the required
  direction. The uniform regime (4) then gives `≫_{δ,A} N`.
* **§8, the upper constructions.** The diagonal cancellation and the terminal-product approximation,
  including the rank-`r` error `C√(kj/r)` from the random-sign averaging.

## 3. Independent numerical checks

* **(5)** exact on a six-row, three-copy instance (`681.472 = 681.472`).
* **The geometric-mean bound** `G_a ≥ (√(min(a,k))/√(3e))^a` on four `(k,a)` pairs, with room.
* **The log-potential inequality** on a Gaussian and a compactly supported bump, at four values of
  `a`: the gaps are at least `−1.78`, so `C = 2` works.
* **(8)** on six instances `(k,D,side) ∈ {(3,2,1),(3,2,0.3),(4,2,1),(3,3,1),(2,3,1),(4,3,0.5)}` with
  exact moments on the cube: the inequality holds with the uniform constants `c = 0.6` and
  `C_δ = 1.5`. The tightest instance is the cube of volume `1` in `R⁴` at `D = 3`.

## 4. Issues found

No mathematical error was found. Four points are recorded.

1. **The constants in (8) are not tracked.** The paper writes `c` and `C_δ` without values; the
   tested instances need a modest loss (`c ≈ 0.6`, `C_δ ≈ 1.5`), consistent with the proof but not
   verified there.
2. **The recursion for `l_a` is the least transparent step.** The two-orderings argument and the
   step `s_{α+e_i} ≤ √m·s_α` were not re-derived line by line; every surrounding inequality checks
   out.
3. **The `j = 1` rank-loss bound and the assembly of the lower bound from (15)** were checked at the
   level of the stated estimates, not line by line.
4. **A presentational point.** In the arithmetic-geometric-mean step, `s_α` is introduced as the
   distance of `z^α`, while the determinant uses the normalized monomials `√(a!/α!)z^α`; the two
   are consistent with `|det Z_A|^{1/B_D} = G_D e^{l_D}`, but the text should say which distance is
   meant.

## 5. Scope, and what remains open

* **What is closed.** A fifth subclass of the admissible inputs of §6.2(6) for the fixed normalized
  encoding: certificates that combine all signed terms into a single residual of the displayed form
  and pay a moment `‖Z‖_p^{1/h}` of it, with a transcript-dependent rank-`R` correction, a
  polynomial cancellation of total degree at most `2j−1`, and `r` arbitrary separated products.
  Unlike the fourth round, the charge is a moment rather than a supremum over rectangles, so the
  class is not covered by MA33.
* **The moment threshold.** At one copy `𝒬_p ≍ N min{1,√(p/k)}`, so the obstruction sets in at moment
  order comparable to `k`; a root-mean-square charge alone can be small.
* **What is not closed.** The paper's own list: the uniform signed estimate at the actual centre,
  including exceptional `N`; conditional reductions outside the refuted regimes; the remaining
  inputs of §6.2, including proofs charging only the central error, other information rules, or no
  numerical approximation; and the precise rates in the gap between the two bounds.
* **Round accounting.** Rounds one to five close the subclasses recorded as Items 175, 176, 177, 178
  and 179. All five are interface-relative, and none of them touches §6.2(1)-(5), the constructive
  route, or a conditional reduction outside these classes. Item 173 therefore stays `pending`.
* **Not claimed.** No Lean verification of the paper, and no Type-II estimate.

## 6. Viewer sync and files

`ATG.json` records MA35 in `meta.source`, and adds the dead off-path child Item 179
`pressure-magnitude-moment-threshold` under Item 173, whose status stays `pending` and whose
difficulty stays `1.4`.

* `Item-173-v5.tex` / `Item-173-v5.pdf` — the audited paper.
* `PROBLEM-173-v5.md` — the self-contained statement it answers.
* `Item-173-adaptive-certificates.md` / `Item-173-adaptive-certificates.pdf` — the fourth round
  (MA33), whose supremum charge this round replaces by a moment charge.
* `Item-173-Obstruction.tex` / `Item-173-Obstruction.pdf` — the third round (MA32), whose §4.9 is the
  paper's only arithmetic input.
