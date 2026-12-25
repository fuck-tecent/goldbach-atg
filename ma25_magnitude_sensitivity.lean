import Mathlib
import ma10_bridge
import ma20_literal_encoding
import ma20_literal_valuation
import ma20_literal_rate
import ma23_corr_encoding
import ma24_magnitude_nogo
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Proof

/-!
# MA25 Item 168: which absolute values make the price see coefficient magnitude

This file closes the node `pressure-magnitude-sensitivity` (Item 168, sub-problem M2 of
`pressure-magnitude-bridge`) of `ATG.json`.  The question is: for which `v : AbsoluteValue K ℝ` does
a price `p : PlanePrice v = Price Flat.width v` have a cost that is **not** invariant under
coefficient scaling — the usual Archimedean absolute value on `ℂ`, or a nonarchimedean `v` of the
Dwork/Artin–Hasse type (`v p < 1` for a prime `p`)?

The determination, all of it kernel-checked here:

* **Part 0 — the exact scaling law, for every `v`.**  For every field `K`, every absolute value
  `v`, every price `p : PlanePrice v`, every array `a` and every scalar `c`,
  `cost (scaleCoeffK a c) = logBot (v (c ^ n)) + cost a` (`cost_scaleCoeffK`); for `c ≠ 0` and a
  nonzero sector, `rate (scaleCoeffK a c) = rate a + log (v c)` (`rate_scaleCoeffK`); and
  `pressure (scaleCoeffK a c) = pressure a + log (v c)` (`pressure_scaleCoeffK`).  So the price
  reads coefficient magnitude **exactly** through `log v`, with weight one per copy.

* **Part 1 — the determination.**  A price is scale-blind exactly when `v` is the trivial absolute
  value (`scaleBlind_iff_eq_trivial`, `cost_scaleCoeffK_eq_of_scaleBlind`,
  `cost_scaleCoeffK_ne_of_not_scaleBlind`): the Item 160 valuation `literalAV = trivAV ℂ` is the
  unique scale-blind choice, and every nontrivial `v` sees magnitude.  The Archimedean candidate is
  excluded structurally: `FlexPrice.ultra` forces `IsNonarchimedean v`, so the complex modulus
  admits **no** `PlanePrice` at all (`isEmpty_planePrice_of_not_isNonarchimedean`,
  `isEmpty_planePrice_complexAV`, and the general `not_isNonarchimedean_of_one_add_one`).

* **Part 2 — what a magnitude-sensitive valuation actually sees.**  For every `v` and every price,
  `log (v (a.coeff l d)) + a.score d ≤ a.pressure p` for every nonzero coefficient
  (`log_v_coeff_add_score_le_pressure`): this generalizes the MA21.2 floor
  (`pressure_nonneg_of_coeff_eq_one`, re-derived here as the instance `a.coeff l d = 1`), and it is
  the precise sense in which a nontrivial `v` "sees" the coefficients.  For the (E) encoding of
  MA23 the pressure is computed **exactly**, for every `v` and every price:
  `pressure (corrArray U N) p = log (v (φ(N)·T^×(U,N)))` (`pressure_corrArray`).  So with a
  magnitude-sensitive valuation the pressure statement of (C) is exactly the `v`-adic smallness of
  the correlation — a valuation statement, not an Archimedean one.

* **Part 3 — the consequence for M3.**  A magnitude-sensitive valuation does **not** escape the
  Item 167 no-go.  If `v c₀ < 1` and `‖c₀‖ > 1` (which holds for every Dwork-type valuation, with
  `c₀` a rational prime), then for every price `p : PlanePrice v`, every array with a nonzero sector
  and every `δ, B`, some nonzero scaling has `pressure ≤ -δ` and encoded magnitude `> B`
  (`exists_scaleCoeff_pressure_le_sector_gt`); hence no (M)-statement holds on a scale-closed class
  (`not_magnitudeBridgeV_of_scale_closed`), in particular not on the (E) class
  (`not_corrMagnitudeBridge_v`, `not_corrMagnitudeBridge_v_20`).  The scaling direction that lowers
  the pressure is exactly the direction that raises the Archimedean magnitude.

What is **not** claimed: no strictly contracting comparison (Item 165), no magnitude bridge for a
normalized encoding (Item 169), no Type-II estimate.  As in Items 160–161, 164 and 167 the
statements quantifying over `p : PlanePrice v` are conditional on the existence of such a price;
none is constructed here.  No production module, trusted import list, or platform catalogue was
changed.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
open B1B1Port.ATGTypeII B1B1Port.MA10 B1B1Port.MA20 B1B1Port.MA4 B1B1Port.MA23 B1B1Port.MA24

namespace B1B1Port.MA25

noncomputable section
open scoped Classical

/-! ## Part 0: the exact scaling law for an arbitrary absolute value -/

/-- Uniform coefficient scaling of a graded array over an arbitrary coefficient field.  For
`K = ℂ` this is the Item 160 `scaleCoeff`. -/
def scaleCoeffK {K L X I : Type} [CommMonoid K] (a : Graded K L X I) (c : K) : Graded K L X I :=
  { a with coeff := fun l d => c * a.coeff l d }

@[simp] lemma scaleCoeffK_coeff {K L X I : Type} [CommMonoid K] (a : Graded K L X I) (c : K)
    (l : L) (d : Deg X I) : (scaleCoeffK a c).coeff l d = c * a.coeff l d := rfl

@[simp] lemma scaleCoeffK_score {K L X I : Type} [CommMonoid K] (a : Graded K L X I) (c : K) :
    (scaleCoeffK a c).score = a.score := rfl

@[simp] lemma scaleCoeffK_row {K L X I : Type} [CommMonoid K] (a : Graded K L X I) (c : K) :
    (scaleCoeffK a c).row = a.row := rfl

@[simp] lemma scaleCoeffK_tap {K L X I : Type} [CommMonoid K] (a : Graded K L X I) (c : K) :
    (scaleCoeffK a c).tap = a.tap := rfl

@[simp] lemma scaleCoeffK_label {K L X I : Type} [CommMonoid K] (a : Graded K L X I) (c : K) :
    (scaleCoeffK a c).label = a.label := rfl

/-- Over `ℂ` the general scaling is the Item 160 one. -/
lemma scaleCoeffK_eq_scaleCoeff {L X I : Type} (a : Graded ℂ L X I) (c : ℂ) :
    scaleCoeffK a c = scaleCoeff a c := rfl

/-- Scaling the coefficients scales every sector value by `c ^ n`. -/
lemma scaleCoeffK_sector {K L X I : Type} [CommMonoid K] (a : Graded K L X I) (c : K) (n : ℕ)
    (d : Deg X I) (z : (Fin n → L) × Word n d) :
    (scaleCoeffK a c).sector n d z = c ^ n * a.sector n d z := by
  change (∏ i : Fin n, (c * a.coeff (z.1 i) (z.2 i))) =
    c ^ n * ∏ i : Fin n, a.coeff (z.1 i) (z.2 i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma scaleCoeffK_sector_fun {K L X I : Type} [CommMonoid K] (a : Graded K L X I) (c : K)
    (n : ℕ) (d : Deg X I) :
    (scaleCoeffK a c).sector n d = (c ^ n) • a.sector n d := by
  funext z
  simp [scaleCoeffK_sector, Pi.smul_apply]

lemma scaleCoeffK_sectorView {K L X I : Type} [CommMonoid K] [Finite X] [Finite I]
    (a : Graded K L X I) (c : K) (n : ℕ) (d : Deg X I) :
    (scaleCoeffK a c).sectorView n d = a.sectorView n d := rfl

/-- For `c ≠ 0` the nonzero sectors are the same before and after scaling. -/
lemma scaleCoeffK_sector_ne_zero_iff {K L X I : Type} [Field K] (a : Graded K L X I) {c : K}
    (hc : c ≠ 0) (n : ℕ) (d : Deg X I) :
    (scaleCoeffK a c).sector n d ≠ 0 ↔ a.sector n d ≠ 0 := by
  constructor
  · intro h h0
    exact h (funext fun z => by simp [scaleCoeffK_sector, congrFun h0 z])
  · intro h h0
    refine h (funext fun z => ?_)
    have hz : c ^ n * a.sector n d z = 0 := by
      simpa [scaleCoeffK_sector] using congrFun h0 z
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero n hc)

lemma scaleCoeffK_scaleCoeffK {K L X I : Type} [CommMonoid K] (a : Graded K L X I) (c c' : K) :
    scaleCoeffK (scaleCoeffK a c) c' = scaleCoeffK a (c' * c) := by
  cases a
  simp only [scaleCoeffK, mul_assoc]

@[simp] lemma scaleCoeffK_one {K L X I : Type} [CommMonoid K] (a : Graded K L X I) :
    scaleCoeffK a 1 = a := by
  cases a
  simp only [scaleCoeffK, one_mul]

/-- **The exact cost law.**  For every absolute value `v`, every price over it and every scalar `c`,
uniformly scaling the coefficients changes the cost of an `n`-copy sector by exactly
`logBot (v (c ^ n))`. -/
theorem cost_scaleCoeffK {K L X I : Type} [Field K] [Finite L] [Finite X] [Finite I]
    (v : AbsoluteValue K ℝ) (p : PlanePrice v) (a : Graded K L X I) (c : K) (n : ℕ)
    (d : Deg X I) :
    (scaleCoeffK a c).cost p n d = logBot (v (c ^ n)) + a.cost p n d := by
  unfold Graded.cost
  rw [scaleCoeffK_sectorView, scaleCoeffK_sector_fun]
  exact p.cost_smul (a.sectorView n d) (c ^ n) (a.sector n d)

/-- **The exact rate law.**  For `c ≠ 0` and a nonzero `n`-copy sector, scaling the coefficients
adds exactly `log (v c)` to the rate — one unit of `log v` per copy. -/
theorem rate_scaleCoeffK {K L X I : Type} [Field K] [Finite L] [Finite X] [Finite I]
    (v : AbsoluteValue K ℝ) (p : PlanePrice v) (a : Graded K L X I) {c : K} (hc : c ≠ 0)
    {n : ℕ} (hn : 0 < n) {d : Deg X I} (hsec : a.sector n d ≠ 0) :
    (scaleCoeffK a c).rate p n d = a.rate p n d + Real.log (v c) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, a.cost p n d = ↑x := ⟨_, a.cost_eq p hn hsec⟩
  have hvc : v c ≠ 0 := (v.ne_zero_iff).mpr hc
  have hlog : logBot (v (c ^ n)) = ↑((n : ℝ) * Real.log (v c)) := by
    rw [map_pow]
    simp only [logBot, pow_ne_zero n hvc, ↓reduceIte, Real.log_pow]
  have hcost : (scaleCoeffK a c).cost p n d = ↑((n : ℝ) * Real.log (v c) + x) := by
    rw [cost_scaleCoeffK v p a c n d, hx, hlog, ← WithBot.coe_add]
  unfold Graded.rate
  rw [hcost, hx, scaleCoeffK_score]
  simp only [WithBot.unbotD_coe]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

private lemma pressure_scaleCoeffK_le {K L X I : Type} [Field K] [Finite L] [Finite X] [Finite I]
    (v : AbsoluteValue K ℝ) (p : PlanePrice v) (a : Graded K L X I) {c : K} (hc : c ≠ 0) :
    (scaleCoeffK a c).pressure p ≤ a.pressure p + (Real.log (v c) : EReal) := by
  refine (scaleCoeffK a c).pressure_le fun n hn d hsec => ?_
  have hsec' : a.sector n d ≠ 0 := (scaleCoeffK_sector_ne_zero_iff a hc n d).mp hsec
  rw [rate_scaleCoeffK v p a hc hn hsec', EReal.coe_add]
  exact add_le_add (a.rate_le_pressure p hn hsec') le_rfl

/-- **The exact pressure law.**  For every absolute value `v`, every price over it and every
`c ≠ 0`, uniformly scaling the coefficients shifts the pressure by exactly `log (v c)`. -/
theorem pressure_scaleCoeffK {K L X I : Type} [Field K] [Finite L] [Finite X] [Finite I]
    (v : AbsoluteValue K ℝ) (p : PlanePrice v) (a : Graded K L X I) {c : K} (hc : c ≠ 0) :
    (scaleCoeffK a c).pressure p = a.pressure p + (Real.log (v c) : EReal) := by
  refine le_antisymm (pressure_scaleCoeffK_le v p a hc) ?_
  have h2 := pressure_scaleCoeffK_le v p (scaleCoeffK a c) (inv_ne_zero hc)
  rw [scaleCoeffK_scaleCoeffK, inv_mul_cancel₀ hc, scaleCoeffK_one, map_inv₀, Real.log_inv] at h2
  calc a.pressure p + (Real.log (v c) : EReal)
      ≤ ((scaleCoeffK a c).pressure p + ((-Real.log (v c) : ℝ) : EReal)) +
          (Real.log (v c) : EReal) := add_le_add h2 le_rfl
    _ = (scaleCoeffK a c).pressure p := by
        rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]

/-! ## Part 1: the determination — scale-blindness is exactly triviality -/

/-- An absolute value is **scale-blind** when every nonzero scalar has absolute value `1`; this is
exactly the condition under which a price over `v` cannot see coefficient magnitude. -/
def ScaleBlind {K : Type} [Field K] (v : AbsoluteValue K ℝ) : Prop :=
  ∀ c : K, c ≠ 0 → v c = 1

/-- Scale-blindness is exactly the trivial absolute value. -/
theorem scaleBlind_iff_eq_trivial {K : Type} [Field K] (v : AbsoluteValue K ℝ) :
    ScaleBlind v ↔ v = trivAV K := by
  constructor
  · intro h
    ext x
    by_cases hx : x = 0
    · simp [hx]
    · simp [trivAV_apply, hx, h x hx]
  · intro h c hc
    rw [h, trivAV_eq_one hc]

/-- The Item 160 valuation is scale-blind. -/
theorem literalAV_scaleBlind : ScaleBlind literalAV :=
  fun _ hc => literalAV_eq_one_of_ne_zero hc

/-- **Scale-blind `v`: the price cannot see coefficient magnitude.**  The Item 160 statement
`cost_scaleCoeff_literalAV`, for every scale-blind `v`. -/
theorem cost_scaleCoeffK_eq_of_scaleBlind {K L X I : Type} [Field K] [Finite L] [Finite X] [Finite I]
    {v : AbsoluteValue K ℝ} (hv : ScaleBlind v) (p : PlanePrice v) (a : Graded K L X I)
    {c : K} (hc : c ≠ 0) (n : ℕ) (d : Deg X I) :
    (scaleCoeffK a c).cost p n d = a.cost p n d := by
  rw [cost_scaleCoeffK, map_pow, hv c hc, one_pow]
  simp [logBot]

/-- ... and so the pressure is unchanged as well. -/
theorem pressure_scaleCoeffK_eq_of_scaleBlind {K L X I : Type} [Field K] [Finite L] [Finite X]
    [Finite I] {v : AbsoluteValue K ℝ} (hv : ScaleBlind v) (p : PlanePrice v)
    (a : Graded K L X I) {c : K} (hc : c ≠ 0) :
    (scaleCoeffK a c).pressure p = a.pressure p := by
  rw [pressure_scaleCoeffK v p a hc, hv c hc, Real.log_one, EReal.coe_zero, add_zero]

/-- **Nontrivial `v`: the price does see coefficient magnitude.**  If some nonzero `c` has
`v c ≠ 1`, then for every price over `v` and every array with a nonzero `n`-copy sector, the cost
of the scaled array differs from the original cost. -/
theorem cost_scaleCoeffK_ne_of_not_scaleBlind {K L X I : Type} [Field K] [Finite L] [Finite X]
    [Finite I] {v : AbsoluteValue K ℝ} {c : K} (hc : c ≠ 0) (hvc : v c ≠ 1)
    (p : PlanePrice v) (a : Graded K L X I) {n : ℕ} (hn : 0 < n) {d : Deg X I}
    (hsec : a.sector n d ≠ 0) :
    (scaleCoeffK a c).cost p n d ≠ a.cost p n d := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, a.cost p n d = ↑x := ⟨_, a.cost_eq p hn hsec⟩
  have hvc0 : v c ≠ 0 := (v.ne_zero_iff).mpr hc
  have hvn : v c ^ n ≠ 1 := by
    intro h1
    rcases eq_or_lt_of_le (v.nonneg c) with h0 | hpos
    · exact hvc0 h0.symm
    · have h2 : v c = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : v c ^ n < 1 ^ n := pow_lt_pow_left₀ hlt hpos.le hn.ne'
          rw [one_pow] at this
          exact absurd h1 this.ne
        · have : 1 ^ n < v c ^ n := pow_lt_pow_left₀ hgt zero_le_one hn.ne'
          rw [one_pow] at this
          exact absurd h1 this.ne'
      exact hvc h2
  have hlog : Real.log (v c ^ n) ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.mp h0 with h | h | h
    · exact pow_ne_zero n hvc0 h
    · exact hvn h
    · have : 0 ≤ v c ^ n := pow_nonneg (v.nonneg c) n
      linarith
  intro heq
  rw [cost_scaleCoeffK, map_pow, hx] at heq
  simp only [logBot, pow_ne_zero n hvc0, ↓reduceIte] at heq
  rw [← WithBot.coe_add, WithBot.coe_eq_coe] at heq
  exact hlog (by linarith)

/-- Every nontrivial absolute value has an element of absolute value `< 1`. -/
theorem exists_v_lt_one_of_not_scaleBlind {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (h : ¬ ScaleBlind v) : ∃ c : K, c ≠ 0 ∧ v c < 1 := by
  obtain ⟨c, hc, hvc⟩ : ∃ c : K, c ≠ 0 ∧ v c ≠ 1 := by
    by_contra h'
    exact h fun c hc => by
      by_contra hvc
      exact h' ⟨c, hc, hvc⟩
  rcases lt_or_gt_of_ne hvc with hlt | hgt
  · exact ⟨c, hc, hlt⟩
  · refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt

/-! ### The Archimedean candidate is excluded by the structure of a price -/

/-- `FlexPrice.ultra` is a field of the structure, so no price exists over an absolute value that
is not nonarchimedean. -/
theorem isEmpty_planePrice_of_not_isNonarchimedean {K : Type} [Field K]
    (v : AbsoluteValue K ℝ) (h : ¬ IsNonarchimedean v) : IsEmpty (PlanePrice v) :=
  ⟨fun p => h p.ultra⟩

/-- An absolute value with `1 < v (1 + 1)` is not nonarchimedean. -/
theorem not_isNonarchimedean_of_one_add_one {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (h : 1 < v (1 + 1)) : ¬ IsNonarchimedean v := by
  intro hna
  have h1 : v (1 + 1) ≤ max (v 1) (v 1) := hna 1 1
  rw [map_one, max_self] at h1
  exact not_lt_of_ge h1 h

/-- The usual Archimedean absolute value on `ℂ` (the complex modulus). -/
def complexAV : AbsoluteValue ℂ ℝ := NormedField.toAbsoluteValue ℂ

@[simp] lemma complexAV_apply (x : ℂ) : complexAV x = ‖x‖ := rfl

/-- The complex modulus is not nonarchimedean. -/
theorem not_isNonarchimedean_complexAV : ¬ IsNonarchimedean complexAV := by
  refine not_isNonarchimedean_of_one_add_one complexAV ?_
  simp only [complexAV_apply]
  norm_num

/-- **The Archimedean candidate admits no price at all**: there is no `PlanePrice` over the complex
modulus, so the price can never see an Archimedean coefficient magnitude. -/
theorem isEmpty_planePrice_complexAV : IsEmpty (PlanePrice complexAV) :=
  isEmpty_planePrice_of_not_isNonarchimedean complexAV not_isNonarchimedean_complexAV

/-! ## Part 2: what a magnitude-sensitive valuation actually sees -/

/-- **The price sees coefficient magnitude from below.**  For every absolute value `v`, every price
over it, every array and every nonzero coefficient, the pressure is at least
`log (v (a.coeff l d)) + a.score d`: `Price.entry_le_cost` at the one-copy sector.  This is the
precise sense in which a nontrivial `v` "sees" the coefficients, and it is what the Item 160
valuation cannot do. -/
theorem log_v_coeff_add_score_le_pressure {K L X I : Type} [Field K] [Finite L] [Finite X]
    [Finite I] (v : AbsoluteValue K ℝ) (p : PlanePrice v) (a : Graded K L X I) (l : L)
    (d : Deg X I) (hcoeff : a.coeff l d ≠ 0) :
    (Real.log (v (a.coeff l d)) + a.score d : EReal) ≤ a.pressure p := by
  let z : (Fin 1 → L) × Word 1 d := (fun _ => l, ⟨fun _ => d, by simp⟩)
  have hval : a.sector 1 d z = a.coeff l d := by simp [Graded.sector_apply, z]
  have hsec : a.sector 1 d ≠ 0 := by
    intro h0
    have h1 := congrFun h0 z
    rw [hval] at h1
    exact hcoeff h1
  have hent := p.entry_le_cost (a.sectorView_separates 1 d) (a.sector 1 d) z
  rw [hval] at hent
  have hlog : logBot (v (a.coeff l d)) = ↑(Real.log (v (a.coeff l d))) := by
    simp only [logBot, (v.ne_zero_iff).mpr hcoeff, ↓reduceIte]
  have hent' : (Real.log (v (a.coeff l d)) : WithBot ℝ) ≤ a.cost p 1 d := by
    rw [← hlog]
    exact hent
  rw [a.cost_eq p Nat.zero_lt_one hsec, WithBot.coe_le_coe] at hent'
  simp only [Nat.cast_one, one_mul] at hent'
  have hrate : Real.log (v (a.coeff l d)) + a.score d ≤ a.rate p 1 d := by linarith
  exact (EReal.coe_le_coe_iff.mpr hrate).trans (a.rate_le_pressure p Nat.zero_lt_one hsec)

/-- **The MA21.2 floor, re-derived.**  A zero-score array with a coefficient equal to `1` has
nonnegative pressure for **every** absolute value and **every** price over it.  So on such an
encoding a strict contraction can never come from the absolute value alone. -/
theorem pressure_nonneg_of_coeff_eq_one {K L X I : Type} [Field K] [Finite L] [Finite X] [Finite I]
    (v : AbsoluteValue K ℝ) (p : PlanePrice v) (a : Graded K L X I) (l : L) (d : Deg X I)
    (hcoeff : a.coeff l d = 1) (hscore : a.score d = 0) :
    (0 : EReal) ≤ a.pressure p := by
  have h := log_v_coeff_add_score_le_pressure v p a l d (by rw [hcoeff]; exact one_ne_zero)
  simp only [hcoeff, map_one, Real.log_one, hscore, EReal.coe_zero, add_zero] at h
  exact h

/-- The Item 159 bare encoding has nonnegative pressure for every absolute value and every price:
the unit coordinate `bridgeA U N none = 1` pins it.  This is `ma21_floor.lean`, re-derived here from
`log_v_coeff_add_score_le_pressure`. -/
theorem literalCharArray_pressure_nonneg_v (U N : ℕ) (v : AbsoluteValue ℂ ℝ) (p : PlanePrice v) :
    (0 : EReal) ≤ (literalCharArray U N).pressure p :=
  pressure_nonneg_of_coeff_eq_one v p (literalCharArray U N) none baseDeg
    (by simp [literalCharArray, bridgeA, baseDeg]) (by simp [literalCharArray])

/-- **Interaction with the MA21.2 floor.**  For every absolute value and every price, scaling the
Item 159 array by `c` shifts its pressure by exactly `log (v c)`.  So the floor `pressure ≥ 0` holds
for the unscaled bare encoding — for every `v`, because its unit coordinate is `1` — and it is
destroyed by scaling exactly because scaling destroys the unit coordinate: the scaled array encodes
`c`-times the correlation, not the correlation. -/
theorem pressure_scaleCoeff_literalCharArray (U N : ℕ) (v : AbsoluteValue ℂ ℝ) (p : PlanePrice v)
    {c : ℂ} (hc : c ≠ 0) :
    (scaleCoeff (literalCharArray U N) c).pressure p =
      (literalCharArray U N).pressure p + (Real.log (v c) : EReal) :=
  pressure_scaleCoeffK v p (literalCharArray U N) hc

/-- **General-`v` form of MA23's `cost_eq_zero_literalAV`.**  For an array with trivial label view
and origin placements, the cost of a sector is exactly `logBot (v (·))` at a largest entry. -/
theorem cost_eq_logBot_of_trivial_placements {L X I : Type} [Finite L] [Finite X] [Finite I]
    (v : AbsoluteValue ℂ ℝ) (p : PlanePrice v) (a : Graded ℂ L X I) (hl : a.label = ⊥)
    (hr : ∀ x, a.row x = 0) (ht : ∀ i, a.tap i = 0) (n : ℕ) (d : Deg X I)
    (z : (Fin n → L) × Word n d) (hz : ∀ y, v (a.sector n d y) ≤ v (a.sector n d z)) :
    a.cost p n d = logBot (v (a.sector n d z)) := by
  refine le_antisymm ?_ (p.entry_le_cost (a.sectorView_separates n d) (a.sector n d) z)
  have h := p.cost_mono (sectorView_le_atom a hl hr ht n d) (a.sector n d)
  rwa [p.cost_atom 0 (a.sector n d) z hz] at h

/-- The coefficients of the MA23 correlation array: the correlation at `corrDeg`, `0` elsewhere. -/
lemma corrArray_coeff_eq (U N : ℕ) [Fact (1 < N)] (l : Unit) (e : Deg Unit Unit) :
    (corrArray U N).coeff l e = if e = corrDeg then corrValue U N else 0 := by
  cases l
  by_cases he : e = corrDeg
  · subst he
    simp only [↓reduceIte, corrValue]
    exact corrArray_coeff U N
  · simp [corrArray, corrArrayOf, he]

/-- **The cost of every nonzero sector of the correlation encoding**, for every absolute value and
every price: `logBot (v (κ ^ n))`, where `κ = φ(N)·T^×(U,N)`. -/
theorem cost_corrArray (U N : ℕ) [Fact (1 < N)] (v : AbsoluteValue ℂ ℝ) (p : PlanePrice v)
    {n : ℕ} {d : Deg Unit Unit} (hsec : (corrArray U N).sector n d ≠ 0) :
    (corrArray U N).cost p n d = logBot (v (corrValue U N ^ n)) := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hsec
  have hd : d = n • corrDeg := corrArray_sector_degree hz
  subst hd
  let z₀ : (Fin n → Unit) × Word n (n • corrDeg) :=
    (fun _ => (), ⟨fun _ => corrDeg, by simp⟩)
  have hz₀ : (corrArray U N).sector n (n • corrDeg) z₀ = corrValue U N ^ n := by
    rw [Graded.sector_apply]
    have h : ∀ i : Fin n, (corrArray U N).coeff (z₀.1 i) (z₀.2 i) = corrValue U N := by
      intro i
      simp [z₀, corrArray_coeff_eq]
    simp [h]
  have hmax : ∀ y, v ((corrArray U N).sector n (n • corrDeg) y) ≤
      v ((corrArray U N).sector n (n • corrDeg) z₀) := by
    intro y
    by_cases hy : ∀ i : Fin n, y.2 i = corrDeg
    · have hval : (corrArray U N).sector n (n • corrDeg) y = corrValue U N ^ n := by
        rw [Graded.sector_apply]
        have h : ∀ i : Fin n, (corrArray U N).coeff (y.1 i) (y.2 i) = corrValue U N := by
          intro i
          rw [hy i]
          simp [corrArray_coeff_eq]
        simp [h]
      rw [hval, hz₀]
    · have hval : (corrArray U N).sector n (n • corrDeg) y = 0 := by
        obtain ⟨i, hi⟩ := not_forall.mp hy
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [corrArray_coeff_eq, hi])
      rw [hval, map_zero]
      exact v.nonneg _
  rw [cost_eq_logBot_of_trivial_placements v p (corrArray U N) rfl (fun _ => rfl) (fun _ => rfl)
    n (n • corrDeg) z₀ hmax, hz₀]

/-- **The rate of every nonzero sector of the correlation encoding**, for every absolute value and
every price: `log (v (φ(N)·T^×(U,N)))`, independent of the number of copies. -/
theorem rate_corrArray (U N : ℕ) [Fact (1 < N)] (v : AbsoluteValue ℂ ℝ) (p : PlanePrice v)
    {n : ℕ} (hn : 0 < n) {d : Deg Unit Unit} (hsec : (corrArray U N).sector n d ≠ 0) :
    (corrArray U N).rate p n d = Real.log (v (corrValue U N)) := by
  have hκ : corrValue U N ≠ 0 := by
    intro h0
    apply hsec
    funext z
    rw [Graded.sector_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) ?_
    simp [corrArray_coeff_eq, h0]
  have hlog : logBot (v (corrValue U N ^ n)) = ↑((n : ℝ) * Real.log (v (corrValue U N))) := by
    rw [map_pow]
    simp only [logBot, pow_ne_zero n ((v.ne_zero_iff).mpr hκ), ↓reduceIte, Real.log_pow]
  unfold Graded.rate
  rw [cost_corrArray U N v p hsec, hlog]
  have hscore : (corrArray U N).score d = 0 := rfl
  rw [hscore, add_zero]
  simp only [WithBot.unbotD_coe]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- **The exact pressure of the (E) encoding, for every absolute value and every price:**
`pressure (corrArray U N) p = log (v (φ(N)·T^×(U,N)))`.  With the Item 160 valuation this is the
`0` of MA24; with a magnitude-sensitive valuation the pressure statement of (C) is exactly the
`v`-adic smallness of the correlation. -/
theorem pressure_corrArray (U N : ℕ) [Fact (1 < N)] (v : AbsoluteValue ℂ ℝ) (p : PlanePrice v)
    (hT : unitTypeIIAt U N ≠ 0) :
    (corrArray U N).pressure p = (Real.log (v (corrValue U N)) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine (corrArray U N).pressure_le fun n hn d hsec => ?_
    rw [rate_corrArray U N v p hn hsec]
  · have hsec : (corrArray U N).sector 1 corrDeg ≠ 0 := corrArray_sector_one_ne_zero U N hT
    have h := (corrArray U N).rate_le_pressure p Nat.zero_lt_one (d := corrDeg) hsec
    rwa [rate_corrArray U N v p Nat.zero_lt_one hsec] at h

/-- **What a magnitude-sensitive valuation buys for (C).**  The contraction hypothesis
`pressure ≤ -δ` on the (E) encoding is exactly the `v`-adic smallness statement
`v (φ(N)·T^×(U,N)) ≤ e^{-δ}` — a valuation statement about the correlation, not an Archimedean
one. -/
theorem corrArray_pressure_le_iff (U N : ℕ) [Fact (1 < N)] (v : AbsoluteValue ℂ ℝ)
    (p : PlanePrice v) (hT : unitTypeIIAt U N ≠ 0) (δ : ℝ) :
    (corrArray U N).pressure p ≤ -δ ↔ v (corrValue U N) ≤ Real.exp (-δ) := by
  rw [pressure_corrArray U N v p hT, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  exact Real.log_le_iff_le_exp (v.pos (corrValue_ne_zero U N (Fact.out : 1 < N) hT))

/-! ## Part 3: a magnitude-sensitive valuation does not escape the Item 167 no-go -/

/-- (M) for an arbitrary valuation: on every member of the class `𝓔`, the contraction hypothesis
`a.pressure p ≤ -δ` bounds the encoded magnitude by `B`.  This is MA24's `MagnitudeBridge` with
`literalAV` replaced by `v`. -/
def MagnitudeBridgeV {L X I : Type} [Finite L] [Finite X] [Finite I]
    (𝓔 : Graded ℂ L X I → Prop) (v : AbsoluteValue ℂ ℝ) (p : PlanePrice v)
    (n : ℕ) (d : Deg X I) (z : (Fin n → L) × Word n d) (δ B : ℝ) : Prop :=
  ∀ a, 𝓔 a → a.pressure p ≤ -δ → ‖a.sector n d z‖ ≤ B

/-- For a pressure that is not `⊤` and a negative rate `r`, some multiple of `r` drives the pressure
below any prescribed bound. -/
private lemma exists_nat_add_le {x : EReal} (hx : x ≠ ⊤) {r : ℝ} (hr : r < 0) (M : ℝ) :
    ∃ k : ℕ, x + (↑((k : ℝ) * r) : EReal) ≤ (M : EReal) := by
  induction x with
  | bot => exact ⟨0, by simp⟩
  | coe y =>
    obtain ⟨k, hk⟩ := exists_nat_gt ((M - y) / r)
    refine ⟨k, ?_⟩
    have hr' : r ≠ 0 := hr.ne
    have h2 : (k : ℝ) * r < (M - y) / r * r := mul_lt_mul_of_neg_right hk hr
    rw [div_mul_cancel₀ (M - y) hr'] at h2
    have h3 : y + (k : ℝ) * r ≤ M := by linarith
    calc (y : EReal) + (↑((k : ℝ) * r) : EReal)
        = (↑(y + (k : ℝ) * r) : EReal) := (EReal.coe_add y ((k : ℝ) * r)).symm
      _ ≤ (M : EReal) := EReal.coe_le_coe_iff.mpr h3
  | top => exact absurd rfl hx

/-- **The scaling no-go for a magnitude-sensitive valuation.**  Let `v` be an absolute value on `ℂ`
with an element `c₀` that is `v`-adically small (`v c₀ < 1`) and Archimedeanly large
(`1 < ‖c₀‖`).  Then for every price `p : PlanePrice v`, every array `a` with a nonzero sector and
non-`⊤` pressure, and every `δ, B`, some nonzero scaling of the coefficients has pressure `≤ -δ`
and encoded magnitude `> B`: the direction that lowers the pressure is exactly the direction that
raises the Archimedean size. -/
theorem exists_scaleCoeff_pressure_le_sector_gt {L X I : Type} [Finite L] [Finite X] [Finite I]
    (v : AbsoluteValue ℂ ℝ) (p : PlanePrice v) (a : Graded ℂ L X I) (hpress : a.pressure p ≠ ⊤)
    {n : ℕ} (hn : 0 < n) (d : Deg X I) (z : (Fin n → L) × Word n d)
    (hsec : a.sector n d z ≠ 0)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hv : v c₀ < 1) (hnorm : 1 < ‖c₀‖) (δ B : ℝ) :
    ∃ c : ℂ, c ≠ 0 ∧ (scaleCoeff a c).pressure p ≤ -δ ∧ B < ‖(scaleCoeff a c).sector n d z‖ := by
  have hlog : Real.log (v c₀) < 0 := Real.log_neg (v.pos hc₀) hv
  obtain ⟨k₁, hk₁⟩ := exists_nat_add_le hpress hlog (-δ)
  have hsec_pos : 0 < ‖a.sector n d z‖ := norm_pos_iff.mpr hsec
  obtain ⟨k₂, hk₂⟩ := pow_unbounded_of_one_lt ((B + 1) / ‖a.sector n d z‖) hnorm
  let k : ℕ := max k₁ k₂
  have hk₁' : k₁ ≤ k := le_max_left _ _
  have hk₂' : k₂ ≤ k := le_max_right _ _
  refine ⟨c₀ ^ k, pow_ne_zero k hc₀, ?_, ?_⟩
  · have hscale : (scaleCoeff a (c₀ ^ k)).pressure p =
        a.pressure p + (Real.log (v (c₀ ^ k)) : EReal) :=
      pressure_scaleCoeffK v p a (pow_ne_zero k hc₀)
    rw [hscale, map_pow, Real.log_pow]
    have hkr : (k : ℝ) * Real.log (v c₀) ≤ (k₁ : ℝ) * Real.log (v c₀) :=
      mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hk₁') hlog.le
    calc a.pressure p + (↑((k : ℝ) * Real.log (v c₀)) : EReal)
        ≤ a.pressure p + (↑((k₁ : ℝ) * Real.log (v c₀)) : EReal) :=
          add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hkr)
      _ ≤ -δ := hk₁
  · rw [scaleCoeff_sector, norm_mul, norm_pow, norm_pow, ← pow_mul]
    have hkn : k ≤ k * n := by
      have hk' : k ≤ n * k := Nat.le_mul_of_pos_left k hn
      rwa [Nat.mul_comm] at hk'
    have h1 : ‖c₀‖ ^ k₂ ≤ ‖c₀‖ ^ (k * n) := pow_le_pow_right₀ hnorm.le (hk₂'.trans hkn)
    have h2 : (B + 1) / ‖a.sector n d z‖ < ‖c₀‖ ^ (k * n) := hk₂.trans_le h1
    have h3 : B + 1 < ‖c₀‖ ^ (k * n) * ‖a.sector n d z‖ := by
      have := (div_lt_iff₀ hsec_pos).mp h2
      linarith
    linarith

/-- **No (M)-statement on a scale-closed class, for a magnitude-sensitive valuation.**  Unlike the
Item 167 no-go, no contracting encoding has to be supplied: the scaling itself produces encodings
with arbitrarily negative pressure and arbitrarily large encoded magnitude. -/
theorem not_magnitudeBridgeV_of_scale_closed {L X I : Type} [Finite L] [Finite X] [Finite I]
    (𝓔 : Graded ℂ L X I → Prop)
    (hclosed : ∀ a c, 𝓔 a → c ≠ 0 → 𝓔 (scaleCoeff a c))
    (v : AbsoluteValue ℂ ℝ) (p : PlanePrice v)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hv : v c₀ < 1) (hnorm : 1 < ‖c₀‖)
    {n : ℕ} (hn : 0 < n) (d : Deg X I) (z : (Fin n → L) × Word n d)
    (δ B : ℝ) (a : Graded ℂ L X I) (ha : 𝓔 a) (hpress : a.pressure p ≠ ⊤)
    (hsec : a.sector n d z ≠ 0) :
    ¬ MagnitudeBridgeV 𝓔 v p n d z δ B := by
  intro hB
  obtain ⟨c, hc, hpr, hgt⟩ :=
    exists_scaleCoeff_pressure_le_sector_gt v p a hpress hn d z hsec hc₀ hv hnorm δ B
  exact not_lt_of_ge (hB (scaleCoeff a c) (hclosed a c ha hc) hpr) hgt

/-- The (E)-interface instance of `MagnitudeBridgeV`: on every encoding of `φ(N)·T^×(U,N)` at the
correlation degree, the pressure bound `-δ` bounds the encoded magnitude by `ε·N`. -/
def CorrMagnitudeBridgeV (U N : ℕ) (v : AbsoluteValue ℂ ℝ) (p : PlanePrice v) (δ ε : ℝ) : Prop :=
  MagnitudeBridgeV (CorrEncodes U N) v p 1 corrDeg corrSectorOne δ (ε * (N : ℝ))

/-- **A magnitude-sensitive valuation does not rescue the route.**  For every absolute value `v` on
`ℂ` with an element that is `v`-adically small and Archimedeanly large, every price over `v`, every
`δ`, every `ε` and every `(U, N)` with `N > 1` and `T^×(U,N) ≠ 0`, no statement of the form "on
every encoding of `φ(N)·T^×(U,N)`, pressure `≤ -δ` implies encoded magnitude `≤ ε·N`" holds.  The
contraction premise is supplied by the scaling itself, so no free score choice is needed. -/
theorem not_corrMagnitudeBridge_v (U N : ℕ) [Fact (1 < N)] (v : AbsoluteValue ℂ ℝ)
    (p : PlanePrice v) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hv : v c₀ < 1) (hnorm : 1 < ‖c₀‖)
    (hT : unitTypeIIAt U N ≠ 0) (δ ε : ℝ) :
    ¬ CorrMagnitudeBridgeV U N v p δ ε := by
  refine not_magnitudeBridgeV_of_scale_closed (CorrEncodes U N)
    (fun b _ hb hc => corrEncodes_scaleCoeff U N b hb hc) v p hc₀ hv hnorm
    Nat.zero_lt_one corrDeg corrSectorOne δ (ε * (N : ℝ)) (corrArray U N) (corrArray_encodes U N)
    ?_ ?_
  · rw [pressure_corrArray U N v p hT]
    exact EReal.coe_ne_top _
  · exact (corrArray_encodes U N).sector_ne_zero (corrValue_ne_zero U N (Fact.out : 1 < N) hT)

/-- The MA18 certificate `T^×(20) < -2` gives the concrete instance at `N = 20`. -/
theorem not_corrMagnitudeBridge_v_20 (v : AbsoluteValue ℂ ℝ) (p : PlanePrice v)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hv : v c₀ < 1) (hnorm : 1 < ‖c₀‖) (δ ε : ℝ) :
    ¬ CorrMagnitudeBridgeV (cutU 20) 20 v p δ ε := by
  have : Fact (1 < 20) := ⟨by decide⟩
  exact not_corrMagnitudeBridge_v (cutU 20) 20 v p hc₀ hv hnorm unitTypeIIAt_20_ne_zero δ ε

/-- **The Dwork/Artin–Hasse candidate.**  The library's Dwork machinery works with a nonarchimedean
`v` satisfying `v q < 1` for a prime `q`.  For any such `v` the hypothesis of
`not_corrMagnitudeBridge_v` is automatic, with `c₀ = q`: the rational prime `q` is `v`-adically
small and Archimedeanly large.  So the Dwork-type valuation sees coefficient magnitude and still
does not give a magnitude bridge. -/
theorem not_corrMagnitudeBridge_v_of_prime (U N : ℕ) [Fact (1 < N)] (v : AbsoluteValue ℂ ℝ)
    (p : PlanePrice v) {q : ℕ} (hq : 2 ≤ q) (hv : v (q : ℂ) < 1)
    (hT : unitTypeIIAt U N ≠ 0) (δ ε : ℝ) :
    ¬ CorrMagnitudeBridgeV U N v p δ ε := by
  refine not_corrMagnitudeBridge_v U N v p (c₀ := (q : ℂ)) ?_ hv ?_ hT δ ε
  · exact Nat.cast_ne_zero.mpr (by omega)
  · rw [Complex.norm_natCast]
    exact_mod_cast (by omega : 1 < q)

end

end B1B1Port.MA25

#print axioms B1B1Port.MA25.scaleCoeffK_coeff
#print axioms B1B1Port.MA25.scaleCoeffK_score
#print axioms B1B1Port.MA25.scaleCoeffK_row
#print axioms B1B1Port.MA25.scaleCoeffK_tap
#print axioms B1B1Port.MA25.scaleCoeffK_label
#print axioms B1B1Port.MA25.scaleCoeffK_eq_scaleCoeff
#print axioms B1B1Port.MA25.scaleCoeffK_sector
#print axioms B1B1Port.MA25.scaleCoeffK_sector_fun
#print axioms B1B1Port.MA25.scaleCoeffK_sectorView
#print axioms B1B1Port.MA25.scaleCoeffK_sector_ne_zero_iff
#print axioms B1B1Port.MA25.scaleCoeffK_scaleCoeffK
#print axioms B1B1Port.MA25.scaleCoeffK_one
#print axioms B1B1Port.MA25.cost_scaleCoeffK
#print axioms B1B1Port.MA25.rate_scaleCoeffK
#print axioms B1B1Port.MA25.pressure_scaleCoeffK
#print axioms B1B1Port.MA25.scaleBlind_iff_eq_trivial
#print axioms B1B1Port.MA25.literalAV_scaleBlind
#print axioms B1B1Port.MA25.cost_scaleCoeffK_eq_of_scaleBlind
#print axioms B1B1Port.MA25.pressure_scaleCoeffK_eq_of_scaleBlind
#print axioms B1B1Port.MA25.cost_scaleCoeffK_ne_of_not_scaleBlind
#print axioms B1B1Port.MA25.exists_v_lt_one_of_not_scaleBlind
#print axioms B1B1Port.MA25.isEmpty_planePrice_of_not_isNonarchimedean
#print axioms B1B1Port.MA25.not_isNonarchimedean_of_one_add_one
#print axioms B1B1Port.MA25.complexAV_apply
#print axioms B1B1Port.MA25.not_isNonarchimedean_complexAV
#print axioms B1B1Port.MA25.isEmpty_planePrice_complexAV
#print axioms B1B1Port.MA25.log_v_coeff_add_score_le_pressure
#print axioms B1B1Port.MA25.pressure_nonneg_of_coeff_eq_one
#print axioms B1B1Port.MA25.literalCharArray_pressure_nonneg_v
#print axioms B1B1Port.MA25.pressure_scaleCoeff_literalCharArray
#print axioms B1B1Port.MA25.cost_eq_logBot_of_trivial_placements
#print axioms B1B1Port.MA25.corrArray_coeff_eq
#print axioms B1B1Port.MA25.cost_corrArray
#print axioms B1B1Port.MA25.rate_corrArray
#print axioms B1B1Port.MA25.pressure_corrArray
#print axioms B1B1Port.MA25.corrArray_pressure_le_iff
#print axioms B1B1Port.MA25.exists_scaleCoeff_pressure_le_sector_gt
#print axioms B1B1Port.MA25.not_magnitudeBridgeV_of_scale_closed
#print axioms B1B1Port.MA25.not_corrMagnitudeBridge_v
#print axioms B1B1Port.MA25.not_corrMagnitudeBridge_v_20
#print axioms B1B1Port.MA25.not_corrMagnitudeBridge_v_of_prime
