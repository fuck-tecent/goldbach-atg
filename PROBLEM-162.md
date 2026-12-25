# Problem 162 — `pressure-final-assembly`

**From the `Pressure/Sector` calculus to `rawTypeII N = o(N)`.**

This document is a self-contained statement of Item 162 of the `pressure-goldbach-bridge`
route (`ATG.json`, node `pressure-final-assembly`, `itemId 162`, status `unstarted`).
It records the arithmetic target, the framework, everything already kernel-checked on
this route (Items 159–161), the exact gap, the obstructions that are already known, and
what a resolution must deliver. It is written so that it can be read without the rest of
`ATG.md`, but every claim carries a file reference so it can be checked.

Repository: `~/github.com/fuck-tencent/goldbach-atg` (Lean 4.36.0, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; do **not** run `lake update`).

---

## 0. What counts as a solution

Deliver exactly one of the following, and say which:

* **(S1) Full closure.** A kernel-checked proof of `RawTypeIILittleO` (§1.1), or of the
  pair "`|unitTypeII N| = o(N)` and `|nonUnitTypeII N| = o(N)`" along even `N`, obtained
  through the `Pressure/Sector` route.
* **(S2) Sharp conditional reduction.** A kernel-checked theorem of the shape
  "if ⟨explicit sector-calculus hypothesis `H`⟩ then `|rawTypeII N| ≤ ε·N` for all
  sufficiently large even `N`", where `H` is either discharged or reduced to a clearly
  stated arithmetic obligation that is strictly weaker than the target.
* **(S3) Rigorous no-go.** A proof (kernel-checked where feasible, otherwise a complete
  paper proof with all constants) that the sector route as posed cannot produce the
  estimate, with the precise reason. This closes the node negatively and is a genuine
  result, not a failure.

Partial deliveries are valuable and should be reported as partial: for example the
formalization of `|nonUnitTypeII N| = o(N)` alone (§4.2, sub-problem A), or a
kernel-checked improvement of the Item 161 floor facts (§3.4).

Hard requirements for any Lean deliverable are in §7.

---

## 1. The arithmetic target

### 1.1 The Type-II sum and the estimate

For even `N`, cutoff `U = ⌊N^{1/5}⌋₊`, truncated Möbius weights `a_m = Σ_{d|m, d>U} μ(d)`
and von Mangoldt `Λ`:

```lean
-- atg_type_ii.lean, namespace B1B1Port.ATGTypeII
noncomputable def truncatedMoebius (U m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d : ℝ)

noncomputable def rawTypeIIAt (U N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
    if U < m ∧ U < n ∧ 2 * (m * n) < N then
      truncatedMoebius U m * ArithmeticFunction.vonMangoldt n *
        ArithmeticFunction.vonMangoldt (N - m * n)
    else 0

noncomputable def rawTypeII (N : ℕ) : ℝ :=
  rawTypeIIAt (⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊) N

def RawTypeIILittleO : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    |rawTypeII N| ≤ ε * (N : ℝ)
```

**The goal is `RawTypeIILittleO`.** It is the classical "Type-II" error term for the
binary Goldbach problem in the form used by the ATG programme; it is open.

The port already contains the abstract interface through which such an estimate is
usually routed (`atg_type_ii.lean:503-565`):

```lean
structure ATGBilinearHeightSystem where
  Tensor : ℕ → Type
  height : ∀ N : ℕ, Tensor N → ℝ
  signedPairing : ∀ N : ℕ, Tensor N → ℝ
  height_nonneg : ∀ N X, 0 ≤ height N X
  signed_height_gain :
    ∀ (N : ℕ) (X : Tensor N) (ε : ℝ), 0 < ε →
      (ε * (N : ℝ) ≤ signedPairing N X ∨ signedPairing N X ≤ -(ε * (N : ℝ))) →
      ε * (N : ℝ) ≤ height N X

structure ATGTypeIIInterface where
  system : ATGBilinearHeightSystem
  witness : ∀ N : ℕ, system.Tensor N
  witness_pairing : ∀ N : ℕ, Even N → system.signedPairing N (witness N) = rawTypeII N
  heightBudget : ℕ → ℝ
  heightBudget_nonneg : ∀ N : ℕ, 0 ≤ heightBudget N
  witness_height_le : ∀ N : ℕ, Even N → system.height N (witness N) ≤ heightBudget N
  heightBudget_littleO :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → heightBudget N ≤ ε * (N : ℝ)

theorem rawTypeII_of_atgInterface (I : ATGTypeIIInterface) : RawTypeIILittleO
```

**Warning (M276, `ATG.md:56`).** In the original `openai/math` port,
`rawTypeIILittleO_iff_nonempty_bombieriInterface` shows that "gain + bridge + budget" of
that shape is *equivalent* to the open estimate. An interface is therefore only worth
something if its `signed_height_gain` and its `heightBudget_littleO` are discharged by
content that is not a restatement of the estimate.

### 1.2 The unit / non-unit decomposition

```lean
-- ma10_bridge.lean, namespace B1B1Port.MA10
def reflectedRange (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun s => N / 2 < s ∧ s < N)

def typeIIPairs (U N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
    (fun p => U < p.1 ∧ U < p.2 ∧ 2 * (p.1 * p.2) < N)

noncomputable def unitTypeIIAt (U N : ℕ) : ℝ :=        -- "T^×"
  ∑ p ∈ typeIIPairs U N, if (N - p.1 * p.2).Coprime N then
    truncatedMoebius U p.1 * ArithmeticFunction.vonMangoldt p.2 *
      ArithmeticFunction.vonMangoldt (N - p.1 * p.2) else 0

noncomputable def nonUnitTypeIIAt (U N : ℕ) : ℝ :=     -- "R_N"
  ∑ p ∈ typeIIPairs U N, if (N - p.1 * p.2).Coprime N then 0 else
    truncatedMoebius U p.1 * ArithmeticFunction.vonMangoldt p.2 *
      ArithmeticFunction.vonMangoldt (N - p.1 * p.2)

def cutU (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊
noncomputable def unitTypeII (N : ℕ) : ℝ := unitTypeIIAt (cutU N) N
noncomputable def nonUnitTypeII (N : ℕ) : ℝ := nonUnitTypeIIAt (cutU N) N

theorem rawTypeIIAt_eq_unit_add_nonUnit (U N : ℕ) :
    rawTypeIIAt U N = unitTypeIIAt U N + nonUnitTypeIIAt U N

theorem rawTypeII_eq_unit_add_nonUnit (N : ℕ) :
    rawTypeII N = unitTypeII N + nonUnitTypeII N
```

So `rawTypeII N = T^×(N) + R_N`, where `R_N` collects the pairs whose reflected
prime power `N − mn` is **not** coprime to `N`.

### 1.3 The exact bridge (MA10, kernel-checked)

```lean
noncomputable def Dchi (U N : ℕ) (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ p ∈ typeIIPairs U N,
    (truncatedMoebius U p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) *
      χ ((p.1 * p.2 : ℕ) : ZMod N)

noncomputable def Pchi (N : ℕ) (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ s ∈ reflectedRange N, (ArithmeticFunction.vonMangoldt s : ℂ) * χ (s : ZMod N)

def bridgeA (U N : ℕ) : Option (DirichletCharacter ℂ N) → ℂ
  | some χ => Dchi U N χ
  | none   => 1

def bridgeB (N : ℕ) : Option (DirichletCharacter ℂ N) → ℂ
  | some χ => star (Pchi N χ)
  | none   => 0

def charSign (N : ℕ) (χ : DirichletCharacter ℂ N) : ℤ :=
  if χ (-1) = 1 then 1 else -1

def signTuple {Ch : Type} {n : ℕ} (χ : Ch) (s : Finset (Fin n)) : Fin n → Option Ch :=
  fun k => if k ∈ s then some χ else none

def signProbe {Ch : Type} [Fintype Ch] (sign : Ch → ℤ) (n : ℕ) (i : Fin n → Option Ch) : ℤ :=
  ∑ χ : Ch, ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
    if i = signTuple χ s then sign χ else 0
```

with, from `ma4_root_degree.lean` (namespace `B1B1Port.MA4`),

```lean
def splitPower {I R : Type} [CommSemiring R] (n j : ℕ) (a b : I → R) (i : Fin n → I) : R :=
  (∏ k, (C (a (i k)) + X * C (b (i k)))).coeff j

def splitDot {I R : Type} [Fintype I] [CommRing R] {n : ℕ}
    (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) : R :=
  ∑ i : Fin n → I, (f i : R) * splitPower n j a b i
```

The bridge theorems (`ma10_bridge.lean`, all axiom-clean, 0 `sorry`):

```lean
theorem sum_chars_bridge (U N : ℕ) [Fact (1 < N)] :
    ∑ χ : DirichletCharacter ℂ N, χ (-1) * Dchi U N χ * star (Pchi N χ) =
      (N.totient : ℂ) * (unitTypeIIAt U N : ℂ)

theorem sign_normalized_bridge (U N n : ℕ) [Fact (1 < N)] :
    splitDot (signProbe (charSign N) n) 1 (bridgeA U N) (bridgeB N) =
      (n * (n - 1) : ℂ) * (N.totient : ℂ) * (unitTypeIIAt U N : ℂ)

theorem sign_normalized_bridge_choose (U N n : ℕ) [Fact (1 < N)] :
    splitDot (signProbe (charSign N) n) 1 (bridgeA U N) (bridgeB N) =
      2 * (n.choose 2 : ℂ) * (N.totient : ℂ) * (unitTypeIIAt U N : ℂ)

theorem sign_normalized_bridge_rawTypeII (N n : ℕ) [Fact (1 < N)] :
    splitDot (signProbe (charSign N) n) 1 (bridgeA (cutU N) N) (bridgeB N) =
      (n * (n - 1) : ℂ) * (N.totient : ℂ) * ((rawTypeII N - nonUnitTypeII N : ℝ) : ℂ)

lemma signProbe_charSign_mem (N n : ℕ) (i : Fin n → Option (DirichletCharacter ℂ N)) :
    signProbe (charSign N) n i = 0 ∨ signProbe (charSign N) n i = 1 ∨
      signProbe (charSign N) n i = -1
```

Read: the signed character correlation `Σ_χ χ(−1)·D_χ·conj P_χ` **is** `φ(N)·T^×(N)`
exactly, and it is the first derivative of the split-power form against the two legs
`a = D_·` and `b = conj P_·` for the prescribed sign probe.

**The bridge uses `T^×`, not `rawTypeII`.** The literal form with `rawTypeII` is false:
`ma1_hbridge_false_twelve` proves it fails at `N = 12` for every `n ≥ 2`
(`nonUnitTypeII 12 = −(log 2)²`, `unitTypeII 12 = 0`, `rawTypeII 12 = −(log 2)²`).

### 1.4 What is known about `R_N`

* `R_N = O_η(N^η)` is the standard divisor-count estimate; **it is not formalized**
  (`ATG.md:2582`). It is the only purely analytic ingredient needed to pass from
  `T^×` to `rawTypeII`.
* `R_N` is not always nonzero: `R_12 ≠ 0` (kernel-checked), `R_50000 = 0` numerically,
  and `R_N ≠ 0` at all five tested members of the family `N = p(p+q²)` up to
  `N ≈ 1.7·10^{12}` (`ATG.md:2558-2576`).

Numerical values of `rawTypeII`, `T^×`, `R_N` (`ma10_bridge_check.py`, `ATG.md:2558`):

| `N` | `rawTypeII` | `T^×` | `R_N` |
|---|---|---|---|
| 12 | −0.480453 | 0 | −0.480453 |
| 100 | −52.972617 | −52.492164 | −0.480453 |
| 2000 | −1436.270971 | −1435.790518 | −0.480453 |
| 8000 | −8195.912263 | −8195.431810 | −0.480453 |
| 20000 | −13614.205442 | −13618.905570 | 4.700128 |
| 50000 | −45038.878779 | −45038.878779 | 0.000000 |

---

## 2. The `Pressure/Sector` framework

Everything in this section is in
`ERH/src/OAI/NumberTheory/ExtendedRiemannHypothesis/{Price,Pressure}` and
`Transcendence/src/OAI/NumberTheory/Transcendence/Tensor`, and is `sorry`-free and
axiom-clean (`#print axioms` on `Graded.law` gives `[propext, Classical.choice,
Quot.sound]`). `Plane := EuclideanSpace ℝ (Fin 2)`
(`Transcendence/Tensor/Price.lean:28`).

### 2.1 Prices

```lean
-- Price/Defs.lean
def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x

structure FlexPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = logBot (v c) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Finite Y] {L : Layout S X} {M : Layout S Y}
      {T U} {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T

structure Price {S K : Type} [Field K] (W : Finset S → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s
  width_singleton (a : S) : W {a} = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (W s) (fun i => val L (T i))

abbrev PlanePrice {K : Type} [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v

def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial

structure ColdPrice (K : Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)
```

Facts that matter for the problem:

* **`ultra : IsNonarchimedean v` is a field of `FlexPrice`.** Hence a `PlanePrice` exists
  only for nonarchimedean `v`; the complex modulus admits no `PlanePrice` at all.
* `Flat.width S` is the Gaussian mean width of the finite site set `S`
  (`Transcendence/Tensor/Flat/Defs.lean:30`), `0` on singletons.
* `soft w c = if w = 0 then sup c else w·log(Σ_i exp(c_i / w))` in `WithBot ℝ`: the
  direct-sum law is a LogSumExp with width `W s`.
* Entrywise control is **one-sided and valuation-valued**:

```lean
theorem entry_le_cost (h : V.Separates) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ p.cost V T                       -- Price/View/API.lean:193
theorem cost_atom (s : S) (T : X → K) (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    p.cost (atom s X) T = logBot (v (T x))              -- Price/View/API.lean:198
theorem cost_nonneg (p : Price W (trivAV K)) (V : View S X) {T : X → K}
    (h : V.expand T ≠ 0) : 0 ≤ p.cost V T               -- Price/View/API.lean:208
theorem cost_smul (V : View S X) (c : K) (T : X → K) :
    p.cost V (c • T) = logBot (v c) + p.cost V T
theorem cost_exists_term [Nonempty I] (hs : s.Nonempty) (hV : V.supp ⊆ s) (T : I → X → K) :
    ∃ i, p.cost V (∑ j, T j) ≤ p.cost V (T i) + ↑(W s * Real.log (Fintype.card I))
```

  So a price bounds `log v(entry)` from above, for a **nonarchimedean** `v`. It never
  bounds a complex absolute value.
* Monotonicity / product / kernel API: `cost_mono`, `cost_tmul`, `cost_tpow`,
  `cost_comap`, `cost_equiv`, `cost_push`, `cost_mul`, `cost_append`, `cost_kernel`,
  `cost_kernel_image`, `cost_le_of_ires`, `cost_diag` (`Pressure/Sector/Diagonal.lean:28`).
* `p.cost V T = ⊥ ↔ V.expand T = 0`; with `V.Separates`, `p.cost V T = ⊥ ↔ T = 0`.

### 2.2 Views

```lean
-- Price/View/Defs.lean
structure View (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}

def View.atom (s : S) (X : Type) : View S X := copy s id
def View.center [Zero S] (V : View S X) : View S X := V ⊔ atom 0 X
def View.Pure (V : View S X) {K : Type} [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K), (∀ i, V.Has i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x
def View.Separates (V : View S X) : Prop := ∀ ⦃x y⦄, (∀ s, V.rel s x y) → x = y
```

`V ≤ W` means "`V` has at least as much information as `W`" (`W.rel s x y → V.rel s x y`),
`⊥` is "no information", `V.prod W`, `V.pi`, `V.pow n`, `V.comap f`, `V.map f`,
`V.join` behave as expected; `V.supp` is the finite set of sites carrying information.

### 2.3 Graded arrays, sectors, cost, rate, pressure

```lean
-- Pressure/Sector/Word.lean, Defs.lean
abbrev Deg (X I : Type*) := (X →₀ ℕ) × (I →₀ ℕ)

structure Word (n : ℕ) {D : Type*} [AddCommMonoid D] (d : D) where
  val : Fin n → D
  sum_eq : ∑ i, val i = d

structure Graded (K L X I : Type) where
  label : View Plane L
  row : X → Plane
  tap : I → Plane
  score : Deg X I →+ ℝ
  coeff : L → Deg X I → K

def Graded.sector [CommMonoid K] (a : Graded K L X I) (n : ℕ) (d : Deg X I)
    (x : (Fin n → L) × Word n d) : K := ∏ i, a.coeff (x.1 i) (x.2 i)

def Graded.degreeView (a : Graded K L X I) : View Plane (Deg X I) := ...
def Graded.sectorView (a : Graded K L X I) (n : ℕ) (d : Deg X I) :
    View Plane ((Fin n → L) × Word n d) :=
  (a.label.center.pow n).prod ((a.degreeView.pow n).comap Word.val)

def Graded.cost (a : Graded K L X I) (p : PlanePrice v) (n : ℕ) (d : Deg X I) : WithBot ℝ :=
  p.cost (a.sectorView n d) (a.sector n d)

def Graded.rate (a : Graded K L X I) (p : PlanePrice v) (n : ℕ) (d : Deg X I) : ℝ :=
  ((a.cost p n d).unbotD 0 + a.score d) / n

def Graded.pressure (a : Graded K L X I) (p : PlanePrice v) : EReal :=
  ⨆ (n : ℕ) (_ : 0 < n) (d : Deg X I) (_ : a.sector n d ≠ 0), (a.rate p n d : EReal)
```

Useful API: `sectorView_separates`, `degreeView_separates`, `cost_eq_bot`,
`cost_eq` (`cost = ↑(n·rate − score)` for `n > 0` and nonzero sector), `cost_lower_iff`,
`rate_le_pressure`, `lt_pressure_iff`, `pressure_le`, `pressure_eq_bot`,
`pressure_le_of_cost_le`, `pressure_add_le`, `pressure_le_add`, `le_pressure`.

### 2.4 The discharged sector calculus

`Graded.law : Law` (`Pressure/Sector/Proof.lean:37`); use `(Graded.law.press p).<law>`.
The eleven laws, in the exact form of `Pressure/Sector/Law.lean` (abbreviated types):

| law | conclusion | hypotheses that carry the content |
|---|---|---|
| `prod` | `(a.prod b).pressure p = a.pressure p + b.pressure p` | — |
| `finite` | `a.pressure p = (p.cost a.label.center (fun l => a.coeff l 0)).unbotD 0` | `[Subsingleton (Deg X I)]`, `a.coeff ≠ 0` |
| `reindex` | `a.pressure p = b.pressure p` | label/degree reindexing equalities |
| `label` | `({a with label := B}).pressure p ≤ a.pressure p` | `B.center ≤ a.label.center` |
| `face` | pressure of the low-weight face `≤ a.pressure p` | `∀ l d, a.coeff l d ≠ 0 → 0 ≤ w d` |
| `diagonal` | `b.pressure p ≤ a.pressure p + η` | `b.coeff l e = a.coeff l (r e)·u (r e)`, `a.degreeView.Pure u`, and `b.score e + Real.log (v (u (r e))) ≤ a.score (r e) + η` on `u (r e) ≠ 0` |
| `kernel` | `b.pressure p ≤ a.pressure p + η` | `b.coeff l e = ∑ᶠ d, a.coeff l d·φ (U l d e)`, `(a.label.center.prod (a.degreeView.prod b.degreeView)).Pure U`, `∀ x, v (φ x) ≤ 1`, finite support, score comparison on nonzero contributions |
| `kernel_copy` | `b.pressure p ≤ a.pressure p + η` | as `kernel`, plus a label change `f : L → L'` and a fresh copy leg `Q` read at one site `s` |
| `convex` | `c.pressure p ≤ s·a.pressure p + t·b.pressure p` | joint convexity in placements and scores |
| `translate` | pressure unchanged under translating all degree legs | `[Subsingleton L]` |
| `wire` | `a.pressure p = ‖a.tap i − a.row x‖ · log(1/(1 − exp(b/‖a.tap i − a.row x‖)))` | one row, one tap, `coeff l d = if d.1 x = d.2 i then 1 else 0`, `score d = b·d.1 x` with `b < 0` |

`Transform` (`Pressure/Sector/Transform.lean:63`) is the structure behind
`kernel_copy`/`kernel`; `Transform.pressure` is proved in `Comparison.lean:130`.
`Laws.contract` (`Pressure/Tag/Contraction.lean:24`) contracts a degree index by a
signed sum with arbitrary multiplier `u`, paying `Real.log (v u)` out of the score, and
preserves pressure.

### 2.5 The counting / budget half

```lean
theorem Transform.pick   -- Comparison.lean:102, w = Flat.width S
    ∃ w : ℝ, ∀ {m n : ℕ} (_ : 0 < m) (_ : 0 < n) {e} (_ : b.sector n e ≠ 0)
      (t : Finset (Deg X I)) (_ : t.Nonempty) (_ : ∀ d, T.Live m n e d → d ∈ t),
    ∃ d ∈ t, a.sector (m * n) d ≠ 0 ∧
      b.rate p n e - η - w * (Real.log t.card / (m * n : ℕ)) ≤ a.rate p (m * n) d

theorem Transform.bound  -- Transform.lean:141
    ∃ D : Deg X I, ∀ m n d, T.Live m n e d → d ≤ (m * n) • D

theorem Graded.count (d : Deg X I) :   -- Count.lean:45
    Tendsto (fun n : ℕ => log (Finset.Iic (n • d)).card / n) atTop (𝓝 0)

theorem Graded.repeat_rate  -- Kernel.lean:62
    a.sector (m * n) (m • e) ≠ 0 ∧ a.rate p n e ≤ a.rate p (m * n) (m • e)
```

Read: the price of blocking a transform is `Flat.width S · log|t| / (m·n)` per copy,
the contributing source degrees are linearly bounded, and the logarithm of the number of
possible totals is `o(n)` after normalization. That is the "`o(N)` budget half" recorded
in `ATG.json` as `pressure-budget` (verified).

### 2.6 What the calculus does **not** provide

* No theorem in `Pressure/Sector` turns a pressure inequality into an inequality for a
  **complex absolute value** or for a **real signed sum**. The calculus compares
  pressures (`EReal`) and prices (`WithBot ℝ`); its only entrywise statement is
  `entry_le_cost`, which controls `log v(entry)` for a nonarchimedean `v`. (A line-level
  grep of the whole `Pressure/` tree for `pressure` on lines mentioning `Real.exp`, `‖`
  or `norm` returns only three comments about "normalized pressure".)
* The only exact pressure evaluation is `Laws.wire`, and its value is nonnegative.
* There is no integrality, house or algebraicity requirement anywhere under `Pressure/`
  (a grep for `IsIntegral`, `house`, `IsAlgebraic` returns nothing), so the two
  obstructions that closed the tensor-dual route are absent by construction
  (`ATG.md:7508-7519`).

---

## 3. What is already established on this route (Items 159–161)

All three files are at the repository root, namespace `B1B1Port.MA20`, Lean 4.36.0,
0 `sorry`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`.

### 3.1 Item 159 — the bare literal encoding (`ma20_literal_encoding.lean`)

```lean
abbrev CharAtomIdx (N : ℕ) := Option (DirichletCharacter ℂ N)   -- none = the unit index

def baseDeg : Deg Unit Unit := (Finsupp.single () 1, 0)
def dirDeg  : Deg Unit Unit := (0, Finsupp.single () 1)

def literalCharArray (U N : ℕ) : Graded ℂ (CharAtomIdx N) Unit Unit where
  label := ⊥
  row := fun _ => (0 : Plane)
  tap := fun _ => (0 : Plane)
  score := 0
  coeff l d := if d = baseDeg then bridgeA U N l
               else if d = dirDeg then bridgeB N l else 0

theorem literalCharArray_support_iff (U N : ℕ) (l : CharAtomIdx N) (d : Deg Unit Unit) :
    (literalCharArray U N).coeff l d ≠ 0 ↔
      (d = baseDeg ∧ bridgeA U N l ≠ 0) ∨ (d = dirDeg ∧ bridgeB N l ≠ 0)

theorem literalCharArray_sector_iff (U N n : ℕ) (d : Deg Unit Unit)
    (z : (Fin n → CharAtomIdx N) × Word n d) :
    (literalCharArray U N).sector n d z ≠ 0 ↔
      ∀ i : Fin n, ((z.2 i = baseDeg ∧ bridgeA U N (z.1 i) ≠ 0) ∨
                    (z.2 i = dirDeg  ∧ bridgeB N (z.1 i) ≠ 0))

theorem literalCharArray_sector_degree_sum {U N n : ℕ} {d : Deg Unit Unit}
    {z : (Fin n → CharAtomIdx N) × Word n d}
    (hz : (literalCharArray U N).sector n d z ≠ 0) : d.1 () + d.2 () = n
```

So the base side `D_χ` (and `1` at the unit index) sits at the degree atom `baseDeg`,
the direction side `conj P_χ` (and `0` at the unit index) at `dirDeg`, with trivial
label view, trivial placements and zero score.

### 3.2 Item 160 — the valuation (`ma20_literal_valuation.lean`)

```lean
abbrev literalAV : AbsoluteValue ℂ ℝ := trivAV ℂ
lemma literalAV_eq_one_of_ne_zero {x : ℂ} (hx : x ≠ 0) : literalAV x = 1
lemma literalAV_log_eq_zero_of_ne_zero {x : ℂ} (hx : x ≠ 0) : Real.log (literalAV x) = 0
lemma kernel_multiplier_literalAV {R : Type} [Semiring R] (φ : R →+* ℂ) (x : R) :
    literalAV (φ x) ≤ 1
lemma val_smul_literalAV ... : p.val L (c • T) = p.val L T          -- c ≠ 0
theorem cost_scaleCoeff_literalAV ... : (scaleCoeff a c).cost p n d = a.cost p n d
theorem pressure_scaleCoeff_literalAV ... : (scaleCoeff a c).pressure p = a.pressure p
theorem pressure_diagonal_literalAV ...  : b.pressure p ≤ a.pressure p + η   -- pure score inequality
theorem pressure_kernel_literalAV ...    : b.pressure p ≤ a.pressure p + η   -- integrality automatic
theorem literalCharArray_score_eq_zero (U N : ℕ) : (literalCharArray U N).score = 0
theorem literalCharArray_diagonal_free ... : b.pressure p ≤ (literalCharArray U N).pressure p
```

Consequences recorded in `ATG.md:7753-7758`: with `v = trivAV ℂ` the valuation budget
contributes **nothing**, scaling coefficients is free, and any budget must come from the
additive `score` or from the price's placement cost.

### 3.3 Item 161 — cost, rate and pressure of the bare encoding are exactly `0`
(`ma20_literal_rate.lean`)

```lean
theorem pressure_literalCharArray_le_unitSource (U N : ℕ) (p : PlanePrice literalAV) :
    (literalCharArray U N).pressure p ≤ (unitSource N).pressure p
theorem pressure_unitSource_eq (N : ℕ) (p : PlanePrice literalAV) :
    (unitSource N).pressure p = 0
theorem literalCharArray_pressure_le_zero (U N : ℕ) (p : PlanePrice literalAV) :
    (literalCharArray U N).pressure p ≤ 0
theorem literalCharArray_rate_eq_zero (U N : ℕ) (p : PlanePrice literalAV) {n : ℕ} (hn : 0 < n)
    {d : Deg Unit Unit} (h : (literalCharArray U N).sector n d ≠ 0) :
    (literalCharArray U N).rate p n d = 0
theorem literalCharArray_cost_eq_zero (U N : ℕ) (p : PlanePrice literalAV) {n : ℕ} (hn : 0 < n)
    {d : Deg Unit Unit} (h : (literalCharArray U N).sector n d ≠ 0) :
    (literalCharArray U N).cost p n d = 0
theorem literalCharArray_pressure_eq_zero (U N : ℕ) (p : PlanePrice literalAV) :
    (literalCharArray U N).pressure p = 0
theorem rate_nonneg_of_score_zero {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a : Graded ℂ L X I) (ha : a.score = 0)
    {n : ℕ} (hn : 0 < n) {d : Deg X I} (h : a.sector n d ≠ 0) : 0 ≤ a.rate p n d
```

Verification (reproduced): `lake env lean ma20_literal_rate.lean` exits 0 with empty
output; `#print axioms` on every declaration above and on `Graded.law` gives
`[propext, Classical.choice, Quot.sound]`.

Independent derivation of the value (no `kernel_copy` needed): with `label = ⊥` and
`row = tap = 0` the sector view collapses to the atom view at the origin
(`rel s z z' ↔ s = 0 → z = z'`), so for a nonzero sector
`cost = logBot (v (sector z)) = logBot 1 = 0` under the trivial absolute value, hence
`rate = (0 + 0)/n = 0` and `pressure = sup 0 = 0` (the one-copy sector at the unit
label and `baseDeg` is nonzero because `bridgeA U N none = 1`).

### 3.4 Two boundary facts that constrain any solution

1. **Zero score and trivial valuation give nonnegative rates.** `rate_nonneg_of_score_zero`
   above: under `literalAV`, `Price.cost_nonneg` makes every nonzero tensor price
   nonnegative, so a zero-score array can never have a negative rate.
2. **The bare array cannot have negative pressure for *any* price and *any* absolute
   value.** The one-copy sector at the unit label has value `1`, and
   `entry_le_cost` gives `cost ≥ logBot (v 1) = 0`; with zero score, `rate ≥ 0`, hence
   `pressure ≥ 0`. (Derived by hand from `entry_le_cost`, `sectorView_separates`,
   `rate_le_pressure`; not machine-checked in the repository.)
   Consequence: a strict contraction on an encoding that still contains the unit
   coordinate with value `1` and zero score requires a **negative score**, not merely a
   nontrivial valuation. Note that `ATG.md:7828-7830` and the `ATG.json` summary of
   Item 161 say "requires a nonzero — negative — score, **or a nontrivial absolute
   value**"; the second alternative is not sufficient for `pressure < 0` on this array,
   and `Transform`'s score hypothesis contains no valuation term (the `Real.log (v u)`
   term appears only in `Laws.diagonal`).

3. **Non-vacuity caveat.** All Item 161 statements quantify over `p : PlanePrice
   literalAV`, and no such price is constructed in the repository (the document says
   so). The ingredients exist in the library: `Price/HeightProfile.lean:120` builds a
   (private) `cold : ColdPrice ℂ` from a tight conic profile, and
   `Price.Height.heightObstruction` proves such a profile exists unconditionally
   (axiom-clean). So a price on `ℂ` with the trivial valuation does exist in the
   library's mathematics; it is simply not exported or instantiated. A solution should
   either instantiate a price or state its results conditionally and say so.

---

## 4. The gap

### 4.1 What must be produced

A solution must supply a chain of four pieces, each of which is currently missing or
vacuous:

* **(E) An encoding of the correlation as a sector quantity.** For each even `N` (and
  each multiplicity `n`), a graded array — or a transform between graded arrays — whose
  sector values, rates or pressure *are* (or bound) the signed correlation
  `Σ_χ χ(−1)·D_χ·conj P_χ = φ(N)·T^×(N)`, or `splitDot (signProbe (charSign N) n) 1
  (bridgeA U N) (bridgeB N) = n(n−1)·φ(N)·T^×(N)`, in a way to which the laws of §2.4
  apply. Item 159 supplies the bare two-degree encoding of the *legs*; it does not
  encode the *sum over characters* or the `n`-copy split-power form.
* **(C) A strictly contracting comparison.** A use of `diagonal` / `kernel` /
  `kernel_copy` / `prod` / `label` / `face` / `convex` / `translate` / `wire` that
  yields `pressure ≤ −δ` with `δ > 0`, or `b.pressure p ≤ a.pressure p + η` with
  `η < 0`, for a price `p` that exists — i.e. a genuine score/valuation/placement gain
  rather than the `0` of Item 161.
* **(M) The magnitude bridge.** A theorem converting the pressure statement of (C) into
  `|T^×(N)| ≤ ε·N` (or directly `|rawTypeII N| ≤ ε·N`) for all sufficiently large even
  `N`. This is the step that "the sector calculus alone does not supply"
  (`ATG.json`, node `pressure-final-assembly`).
* **(A) The non-unit error.** `|nonUnitTypeII N| = o(N)` (the standard estimate is
  `R_N = O_η(N^η)`), so that `rawTypeII N = T^×(N) + R_N` transfers the estimate from
  `T^×` to `rawTypeII`.

### 4.2 The three sub-problems, in increasing difficulty

* **Sub-problem A (`R_N`) is independent of the framework.** `R_N` is a finite sum over
  pairs with `(N − mn, N) > 1`; `Λ(N − mn) ≠ 0` forces `N − mn = p^k` with `p | N`, and
  for each such prime power the pairs with `mn = N − p^k` number at most `d(N − p^k)`.
  With `|truncatedMoebius U m| ≤ d(m)` this gives

  ```latex
  |R_N| \;\le\; \Bigl(\max_{m \le N} d(m)\Bigr)\cdot
  \sum_{\substack{p^k < N \\ p \mid N}} d(N - p^k)\,\log(p^k)
  \;=\; O_\eta(N^\eta),
  ```

  since the number of prime powers `p^k < N` with `p | N` is at most
  `Σ_{p|N} log N / log p ≤ ω(N)·log N / log 2`. Formalizing this needs a usable bound on
  `d(·)` (Mathlib does not, as far as this document's author knows, contain
  `d(n) = O_ε(n^ε)` in ready form). This is the cheapest first deliverable and it is
  worth doing even if the sector route fails.

* **Sub-problem C (contraction) is where the framework's hypotheses bite.** The
  hypotheses that carry content are the score comparisons (`b.score e ≤ a.score d + η`
  on nonzero contributions, or `b.score e + Real.log (v (u (r e))) ≤ a.score (r e) + η`),
  the purity of the kernel over the relevant views, and the integrality condition
  `∀ x, v (φ x) ≤ 1`. Under `literalAV` the valuation terms vanish and integrality is
  automatic, so everything reduces to the additive score, which is a free choice in the
  encoding — a negative score is easy to *write down* and hard to *justify* as a
  statement about `T^×(N)`.

* **Sub-problem M (magnitude) is the real obstacle.** Prices control
  `log v(entry)` for a nonarchimedean `v`; the target is an archimedean magnitude of a
  real signed sum. Under `literalAV` the price is blind to coefficient magnitude
  (`pressure_scaleCoeff_literalAV`), and the bare encoding already sits at the floor
  `0` (§3.3). Any solution must explain how a price/pressure statement becomes a bound
  on `|T^×(N)|` — for instance through a second, archimedean size input combined with a
  divisibility/valuation input, through an exact evaluation (`Laws.wire`), through a
  different coefficient field and valuation, or through a different encoding of the
  correlation whose pressure is computable and negative.

### 4.3 Why the calculus alone cannot close it

`Laws` compare pressures of arrays related by *local* transforms; `Transform.pressure`
converts such a comparison into a rate inequality with a counting overhead
(`Flat.width S · log|t|/(m·n)`) that vanishes per copy. Nothing in the development
relates a pressure to the value of a bilinear form on the coefficients. In particular,
`price` is subadditive and monotone, so it is a bound on magnitudes and is blind to the
signs in `Σ_χ χ(−1)·D_χ·conj P_χ`; a price inequality therefore cannot by itself
distinguish cancellation from non-cancellation. This is the sector-calculus version of
the observation recorded for the tensor-price framework in MA19 §2
(`ATG.md:7328-7381`): an absolute bound proves only what its tightness allows.

---

## 5. Known obstructions and no-gos (do not redo)

| source | content | bearing on Item 162 |
|---|---|---|
| structural | `FlexPrice.ultra : IsNonarchimedean v` is a field; only nonarchimedean `v` admits a `PlanePrice`; `entry_le_cost` bounds `log v(entry)` only | no archimedean magnitude control from prices; the complex modulus is not available |
| MA20.3 §3 | `rate_nonneg_of_score_zero`: under `literalAV`, zero-score arrays have nonnegative rates | `pressure < 0` needs a negative score (or a different valuation/encoding) |
| §3.4 (2) above | bare array: `pressure ≥ 0` for every price and every `v` (unit coordinate pins it) | "a nontrivial absolute value" alone cannot give strict contraction here |
| MA20.2 | under `literalAV` coefficient scaling is free; the price sees placement only | no arithmetic content from `D_χ`, `conj P_χ` under the trivial valuation |
| MA20 §3 | no `IsIntegral` / `house` / `IsAlgebraic` anywhere under `Pressure/` | the two tensor-dual obstructions (ATG Condition 1, Archimedean budget `K = n(D+F+H)`) are absent — this is the route's advantage |
| M270 | `e·N ≤ r log p ≤ log|A| ≤ δ·N` with `δ < e` is impossible: the budget cannot be the Archimedean log-size of the same nonzero integer carrying the `p^r` divisibility | any divisibility-plus-size argument must keep the two budgets on different objects |
| M271 | the exact pointwise gain proposition is false at `N = 24` | do not look for a pointwise gain |
| M276 | `rawTypeIILittleO_iff_nonempty_bombieriInterface`: gain + bridge + budget is equivalent to the open estimate | an interface is not a route unless its gain is discharged by new content |
| M279, M281 | local data does not imply the gain; the gain is a size comparison that is a power saving, stronger than `o(N)` | beware of formulations that quietly demand more than `o(N)` |
| MA11.x | grid/threshold obstructions for the assembler's conclusion; the copied wire instance is dead | do not rebuild the tensor-dual assembler |
| MA12–MA14 | B5b3 refuted for the explicit product candidate; L2 closed negatively; L4 positive but degenerate; L5 open; L2c selected-place no-go | the tensor-dual route's remaining nodes are not a shortcut |
| MA15 | in the character model, a probe carrying the sign-normalized bridge as an identity is forced to be the prescribed sign probe (up to `w·x(u)^n`); the full perturbation-family vanishing cannot be the source of a gain | no "different probe" in the character model; `norm_splitDot_step` is never the sharp consequence of its hypotheses |
| MA16 | the assembler's probe plus the bridge is a *proximity* statement; with the framework's gain budget the package is empty at `N = 20` (`T^×(20) = −log 3·log 11`) | compatibility + proximity would already give the estimate; the obligation is proximity/cheapness, not the probe |
| MA17 | `TP` is conjugation-invariant; padded injective lifts make the atoms cheap; the cheap locus so created rules out a bridge-supported probe | cheapness alone cannot carry the bridge |
| MA18 | `ATG-bridge.tex` is sound as written; its tuple satisfies all five conditions in limiting form while `|T^×(20)| = 2.6344 > 2 = εN` | the written tensor-price conditions do not imply the estimate |
| MA19 | the tensor-price framework gives no leverage (its budget window is nonempty exactly when the estimate holds); the algebraic-value question for `T^×` is at Schanuel level; the bilinear Kloosterman route is the recommended alternative but would replace the framework | if the sector route needs `T^×(N)` to be algebraic, it is blocked at Schanuel |

---

## 6. Candidate levers, and what each would require

1. **Negative score with a justified transform.** Choose `score` so that a
   `diagonal`/`kernel`/`kernel_copy` comparison holds with `η < 0`. Requires: a
   transform whose score inequality is a *true statement about the arithmetic* (not a
   definitional choice), a kernel that is pure over the relevant views, and a source
   array whose pressure is known. The counting overhead of §2.5 then makes the
   comparison asymptotically free.
2. **Nontrivial placements (`row`, `tap`) or label view.** The only exact evaluation in
   the calculus is `Laws.wire`, in which the pressure is
   `‖tap i − row x‖ · log(1/(1 − exp(b/‖tap i − row x‖)))`; placements interact with the
   Gaussian width in `Flat.width`. Requires: an encoding in which the Goldbach
   constraint `s + mn = N` is expressed as a *geometric* coincidence of sites, and a
   price whose placement cost is meaningful (the cold price's `hom` law).
3. **A different encoding of the correlation.** For example: a two-copy product array
   (`Laws.prod`) whose sector at total degree `(n, n)` evaluates `splitDot`; a kernel
   image of a degree-free source as in Item 161's `unitSource`; or an encoding of the
   sum over characters as a single label-leg contraction. Requires: exact sector
   support theorems (as in Item 159) and a comparison law that applies.
4. **A different coefficient field or valuation.** Work over a number field with a
   `p`-adic valuation (the library's `Tag/Dwork.lean`, `Tag/ArtinHasse.lean` and
   `Price/ProductFormula.lean` are the relevant neighbours), or replace `Λ(n) = log n`
   by an algebraic-integer surrogate (MA2 §3's prime-power repair, MA4's root-degree
   encoding). Requires: re-proving the bridge over the new ring (the algebraic part
   `splitDot_signProbe_one` already holds over any commutative ring), and a valuation
   that sees the arithmetic; note MA19 §3's warning that any exact algebraic-value
   requirement on `T^×` is at Schanuel level.
5. **Divisibility plus archimedean size.** The classical way to bound a signed sum:
   force `p^M | value` by a `p`-adic argument and bound `|value|` archimedeanly. The
   framework supplies the valuation side (`Real.log (v u)` in `Laws.diagonal`,
   `Laws.contract`); it does not supply the archimedean side. Requires: two budgets on
   two different objects (M270), and an explicit account of how they combine.
6. **Sub-problem A alone.** Formalize `|nonUnitTypeII N| = o(N)`. Independent of the
   framework, useful in every route, and the cheapest deliverable.

---

## 7. Deliverables and acceptance criteria

* **Toolchain.** Lean `v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
  Mathlib pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Do not run
  `lake update`. Do not edit files under `ERH/src`, `Transcendence/src`,
  `GRH/src`, `.lake`, or the platform's trusted-import list.
* **Files.** New Lean file(s) at the repository root named `ma21_*.lean`, namespace
  `B1B1Port.MA21`, importing only `Mathlib`, the existing `ma*.lean` modules,
  `atg_type_ii`, and `OAI.*` library modules. The `ma*` modules are **not** lake roots,
  so build their `.olean`s first and then check:
  ```text
  lake env lean -o .lake/build/lib/lean/ma20_literal_encoding.olean  ma20_literal_encoding.lean
  lake env lean -o .lake/build/lib/lean/ma20_literal_valuation.olean ma20_literal_valuation.lean
  lake env lean -o .lake/build/lib/lean/ma20_literal_rate.olean       ma20_literal_rate.lean
  lake env lean ma21_<your file>.lean
  ```
* **Hygiene.** Zero `sorry`, zero `admit`, no `native_decide`, no new `axiom` or
  `opaque`. End the file with `#print axioms` for every exported theorem; the output
  must be a subset of `[propext, Classical.choice, Quot.sound]`.
* **Statement discipline.** State exactly what is proved, with the hypotheses visible
  (no hidden `Classical` choices that change the mathematics, no `sorry`-free but
  vacuous quantification — in particular, if a theorem quantifies over
  `p : PlanePrice literalAV`, either instantiate a price or say explicitly that the
  statement is conditional on its existence). Report which of (S1), (S2), (S3) is
  delivered, and list what is *not* claimed (no Type-II estimate unless it is actually
  proved; no claim that a pressure bound yields `rawTypeII N = o(N)` unless the
  bridge (M) is proved).
* **Numerics.** Any numerical claim must be reproducible by a script in the repository
  (the existing `ma10_bridge_check.py`, `ma10_family_check.py`, `ma15_character_check.py`
  are the style to follow) and must be labelled as evidence, not proof.

---

## Appendix A. Exact API quick reference

Namespaces: `OAI.NumberTheory.ExtendedRiemannHypothesis` (prices, views, `Graded`),
`OAI.NumberTheory.Transcendence.Tensor` (layouts, `Flat`, `Plane`),
`B1B1Port.ATGTypeII`, `B1B1Port.MA4`, `B1B1Port.MA10`, `B1B1Port.MA20`.

```lean
-- Prices (Price/Defs.lean, Price/Basic.lean, Price/View/API.lean, Price/View/Sum.lean)
FlexPrice.val, .ultra, .val_eq_bot, .val_tmul, .val_smul, .mono_kernel
Price.width_nonneg, .width_singleton, .direct
FlexPrice.val_nonneg (trivial AV), .real_nonneg, .val_atom, .val_one, .val_const, .val_pure
Price.cost, .cost_atom, .cost_atom_one, .cost_nonneg, .cost_smul, .cost_mono, .cost_tmul,
      .cost_tpow, .cost_comap, .cost_equiv, .cost_push, .cost_mul, .cost_append, .cost_kernel,
      .cost_kernel_image, .cost_le_of_ires, .cost_exists_term, .cost_copies,
      .entry_le_cost, .cost_eq_bot, .cost_eq_bot_of_separates, .cost_zero
logBot, expBot, scaleBot, soft

-- Views (Price/View/Defs.lean)
View, .atom, .center, .prod, .pi, .pow, .comap, .map, .join, .copy, .copies, .supp,
View.Pure, .Has, .Separates, .rel_atom, .rel_center, .rel_prod, .rel_pow, .rel_comap, .ext

-- Sectors (Pressure/Sector/*.lean)
Deg, Word, Graded, Graded.sector, .degreeView, .sectorView, .cost, .rate, .pressure,
Graded.sectorView_separates, .degreeView_separates, .cost_eq_bot, .cost_eq, .cost_lower_iff,
      .rate_le_pressure, .lt_pressure_iff, .pressure_le, .pressure_eq_bot, .le_pressure,
      .pressure_le_of_cost_le, .pressure_add_le, .pressure_le_add,
Graded.Laws (.prod .finite .reindex .label .face .diagonal .kernel .kernel_copy .convex
             .translate .wire), Graded.Law, Graded.law, Graded.law.press,
Transform, Transform.pick, .bound, .pressure, .output_eq_sum, .cost_piece, .cost_output,
Graded.count, Graded.repeat_rate, Graded.split, Graded.prod, Laws.contract
```

## Appendix B. File map

| path | content |
|---|---|
| `ATG.md` | milestone log; MA20 (source reading), MA20.1–MA20.3 (Items 159–161), MA10 (bridge), MA15–MA19 (no-gos) |
| `ATG.json` | node tree; `pressure-final-assembly` (Item 162) is `unstarted`, difficulty 1.5 |
| `atg_type_ii.lean` | `rawTypeII`, `RawTypeIILittleO`, `ATGTypeIIInterface`, `rawTypeII_of_atgInterface` |
| `ma4_root_degree.lean` | `splitPower`, `splitDot`, root-degree atoms |
| `ma10_bridge.lean` | `Dchi`, `Pchi`, `bridgeA`, `bridgeB`, `charSign`, `signProbe`, `sum_chars_bridge`, `sign_normalized_bridge*`, `rawTypeII_eq_unit_add_nonUnit`, `ma1_hbridge_false_twelve` |
| `ma20_literal_encoding.lean` | Item 159: `literalCharArray`, support/sector theorems |
| `ma20_literal_valuation.lean` | Item 160: `literalAV`, scaling-free and discharged-law forms |
| `ma20_literal_rate.lean` | Item 161: `pressure = rate = cost = 0`, `rate_nonneg_of_score_zero` |
| `ERH/src/.../Price/` | `Defs`, `Basic`, `Soft`, `View/*`, `HeightProfile`, `Global`, `ProductFormula`, `Limit`, `Descent`, `Envelope/*` |
| `ERH/src/.../Pressure/Sector/` | `Defs`, `Word`, `Basic`, `Rate`, `Law`, `Transform`, `Comparison`, `Kernel`, `Diagonal`, `Presentation`, `Product`, `Placement`, `Wire`, `Count`, `Proof` |
| `ERH/src/.../Pressure/{Tag,Bose,Exchange,Mask,Measure,PL}/` | neighbouring calculi (`Laws.contract`, phase/envelope laws) |
| `Transcendence/src/.../Tensor/` | `Layout/*`, `Flat/*` (`Flat.width`), `Price.lean` (`Plane`), `Dual/*` (the closed tensor-dual route) |

## Appendix C. Environment and reproduction

```text
cd ~/github.com/fuck-tencent/goldbach-atg
lake env lean --version          # Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
lake env lean -o .lake/build/lib/lean/ma20_literal_encoding.olean  ma20_literal_encoding.lean
lake env lean -o .lake/build/lib/lean/ma20_literal_valuation.olean ma20_literal_valuation.lean
lake env lean ma20_literal_rate.lean          # exit 0, empty output
```

`lake build` does not build the `ma*` modules (they are not roots of any `lean_lib`);
`lake env lean` with the `.olean`s above is the reproducible check. The `ERH` and
`Transcendence` libraries are already built under `.lake/build/lib/lean/OAI/...`.
Scratch files should go under `/tmp/opencode`, not into the repository.

## Appendix D. Glossary

* **Sector** — the `n`-copy tensor `a.sector n d : ((Fin n → L) × Word n d) → K`, a product
  of `n` coefficients whose degree words sum to `d`.
* **Cost / rate / pressure** — `cost` is the price of the sector tensor in its sector
  view; `rate = (cost + score)/n`; `pressure` is the supremum of rates over nonzero
  sectors.
* **Score** — an additive map `Deg X I →+ ℝ` carried by the array; it is the budget that
  pays for transforms (`η`), and the only lever left under the trivial valuation.
* **View** — which data is visible at which site of the plane; `⊥` is no information,
  `atom s X` is the whole label at site `s`, `center` adds the whole label at `0`.
* **Layout / `Flat.width`** — a finite site system, and its Gaussian mean width, which is
  the LogSumExp width in the direct-sum law and the source of the `w·log|t|/(m·n)`
  blocking overhead.
* **`T^×`, `R_N`** — the unit-restricted and non-unit parts of `rawTypeII`; the exact
  bridge sees `T^×` only.
* **literalAV** — the trivial absolute value on `ℂ`, the only canonical nonarchimedean
  absolute value available for the transcendental coefficients.
