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

The original full-rank/incidence-encoding obstruction also remains: `assemblyStep` does not make
the Goldbach tensor cheap.

## 7. Assessment and next concrete targets

The proposed reading is viable as a **research program**, and it avoids M281's fixed-degree
power-saving equivalence because it uses the split-power probe machinery rather than
`BombieriTypeIIGain`. The bottleneck is not algebraic integrality alone; the exact prime-power
decomposition above addresses that part.

The next three concrete targets are, in order:

1. define the finite integral prime-power character format and prove its house bounds;
2. prove uniform all-conjugates TP-cheapness and target proximity;
3. construct a compatible target/probe polarization carrying the signed shared-character
   correlation, then verify the numerical and uniformity budgets.

Until targets 2 and 3 are met, `Multiplicity.assemblyStep` supplies the local mechanism but does
not close `answer.md` step 4. No production module, trusted import list, or platform catalogue was
changed.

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
> Goldbach application and a useful uniform budget remain open; see the final milestone below.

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
├── actual cheap-locus containment                      open (MA11-B3)
├── character growth and composition                    conditional (MA11-B4)
└── specialized / reduced-locus / copy-dependent forms  open (MA11-B5)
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
`Y(u)=a(u)=1`. The construction therefore supplies its vanishing and target-nonvanishing inputs.
At positive copy number, `exists_coefficient_height` also shows that some exponential coefficient
bound `|f(i)|≤exp(Fn)` exists. This is only a separate bound for each constructed probe: no fixed,
`R`-independent height constant is claimed by that lemma. The alphabet bound, target bound,
`D+F+4+H<θP`, and any quantitative conclusion still have to be supplied.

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
assembler is **pending**, not proved or disproved. MA11-B3 is untouched.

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

Flagged (47 nodes): the MA3 obstruction audit subtree (including the logarithmic-independence
shortcut), the MA9 prescribed-support subtree, MA11-A, the MA11-B1–B4 audit pieces, the MA11.1 §3
budget limb and scope nodes, the withdrawn MA11/MA8 §2 claims, MA8 §3–§4 (conditional constraint
and numerics), the dead representation/summation/finite-place/naive-`n=2`/Branch-1 leaves, the
prescribed-support shortcut correction, the closed Mirror subtree, and the M258–M281 dead-model
subtree.

**Explicit exceptions (on-path).** MA11-B5 and its parent container are *not* off-path: MA11.2.3's
normalized reduced-locus polynomial probe is a positive construction candidate (exact single-pair
criterion, kernel-checked), with Goldbach readout compatibility, height rate, TP-cheapness,
proximity budget, and uniform control still open. The secondary routes (Pressure/Sector, Fan,
FrobRead, Primes/Digit) remain on-path as alternative positive routes, and the uniformity
obligation itself is on-path — only its MA11-B audit is off-path. The required hard core
(Goldbach-atom TP-cheapness, probe compatibility, multiplicity-supplied gain, quantitative passage)
is on-path throughout.

No production module, trusted import list, or platform catalogue was changed.
