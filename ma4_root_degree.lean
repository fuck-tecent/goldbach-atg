import Mathlib

/-!
# MA4: root-degree encoding for the ATG bridge

This file formalizes the algebraically checkable parts of `ATG.md` MA4:

* the positive root atoms `q^(1/r) - 1` as algebraic integers in the algebraic
  numbers inside `ℂ`, together with their exact house bound;
* the degree-one split-power calculation for a witness supported on tuples with
  one `Q` and one `P` coordinate;
* the exact bridge limit
  `r² * A_r → Σ f(q,p) log q log p`;
* the sharp Archimedean budget rearrangement from MA4 §2.

The open Diophantine approximation obligation and the finite-place sign
argument of MA4 remain paper-level and are not asserted here.
-/

namespace B1B1Port.MA4

open Polynomial Filter
open scoped Topology BigOperators

noncomputable section

/-! ## The algebraic root atoms -/

/-- The algebraic numbers inside `ℂ`. -/
abbrev qbar : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

lemma real_pos_nat_rpow_pow {q r : ℕ} (hr : 0 < r) :
    ((q : ℝ) ^ (1 / (r : ℝ))) ^ r = (q : ℝ) := by
  have h1 : (1 / (r : ℝ)) = ((r : ℝ)⁻¹) := by rw [one_div]
  rw [h1]
  exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg q) hr.ne'

lemma complex_pos_nat_rpow_pow {q r : ℕ} (hr : 0 < r) :
    ((((q : ℝ) ^ (1 / (r : ℝ)) : ℝ) : ℂ) ^ r) = (q : ℂ) := by
  rw [← Complex.ofReal_pow]
  rw [real_pos_nat_rpow_pow hr]
  norm_num

/-- The positive real `r`-th root of `q`, regarded as an algebraic number. -/
def positiveRoot (q r : ℕ) (hr : 0 < r) : qbar := by
  let x : ℝ := (q : ℝ) ^ (1 / (r : ℝ))
  let z : ℂ := (x : ℂ)
  have hzpow : z ^ r = (q : ℂ) := complex_pos_nat_rpow_pow hr
  have hzint : IsIntegral ℚ z := by
    let p : ℚ[X] := X ^ r - C (q : ℚ)
    have hroot : Polynomial.aeval z p = 0 := by
      simp only [p, map_sub, map_pow, aeval_X, aeval_C]
      rw [hzpow]
      norm_num
    exact IsIntegral.of_aeval_monic (monic_X_pow_sub_C (q : ℚ) hr.ne')
      (by rw [natDegree_X_pow_sub_C]; omega)
      (by rw [hroot]; exact isIntegral_zero)
  exact ⟨z, (mem_integralClosure_iff ℚ ℂ).mpr hzint⟩

@[simp] lemma positiveRoot_coe (q r : ℕ) (hr : 0 < r) :
    (positiveRoot q r hr : ℂ) = (((q : ℝ) ^ (1 / (r : ℝ)) : ℝ) : ℂ) := rfl

lemma positiveRoot_pow (q r : ℕ) (hr : 0 < r) :
    (positiveRoot q r hr) ^ r = (q : qbar) := by
  apply Subtype.ext
  change (((positiveRoot q r hr : ℂ)) ^ r) = (q : ℂ)
  rw [positiveRoot_coe]
  exact complex_pos_nat_rpow_pow hr

/-- `q^(1/r)` is integral over `ℤ`, being a root of `X^r - q`. -/
lemma positiveRoot_isIntegral_int (q r : ℕ) (hr : 0 < r) :
    IsIntegral ℤ (positiveRoot q r hr) := by
  let p : ℤ[X] := X ^ r - C (q : ℤ)
  have hp : p.Monic := monic_X_pow_sub_C (q : ℤ) hr.ne'
  have hroot : Polynomial.aeval (positiveRoot q r hr) p = 0 := by
    simp only [p, map_sub, map_pow, aeval_X, aeval_C]
    rw [positiveRoot_pow (q := q) (r := r) hr]
    norm_num
  exact IsIntegral.of_aeval_monic hp
    (by rw [natDegree_X_pow_sub_C]; omega)
    (by rw [hroot]; exact isIntegral_zero)

/-- All embeddings of `q^(1/r)` have modulus `q^(1/r)`. -/
lemma positiveRoot_norm_map (q r : ℕ) (hr : 0 < r)
    (σ : qbar →+* ℂ) :
    ‖σ (positiveRoot q r hr)‖ = (q : ℝ) ^ (1 / (r : ℝ)) := by
  have hpowC : (σ (positiveRoot q r hr)) ^ r = (q : ℂ) := by
    rw [← map_pow, positiveRoot_pow (q := q) (r := r) hr]
    norm_num
  have hnormpow : ‖σ (positiveRoot q r hr)‖ ^ r = (q : ℝ) := by
    have := congrArg norm hpowC
    simpa [Complex.norm_pow, Complex.norm_natCast] using this
  let y : ℝ := (q : ℝ) ^ (1 / (r : ℝ))
  have hy_nonneg : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hynorm_nonneg : 0 ≤ ‖σ (positiveRoot q r hr)‖ := norm_nonneg _
  have hypow : y ^ r = (q : ℝ) := real_pos_nat_rpow_pow hr
  have hle : ‖σ (positiveRoot q r hr)‖ ≤ y := by
    by_contra h
    have hlt : y < ‖σ (positiveRoot q r hr)‖ := lt_of_not_ge h
    have := (pow_lt_pow_iff_left₀ hy_nonneg hynorm_nonneg hr.ne').mpr hlt
    rw [hypow, hnormpow] at this
    exact lt_irrefl _ this
  have hge : y ≤ ‖σ (positiveRoot q r hr)‖ := by
    by_contra h
    have hlt : ‖σ (positiveRoot q r hr)‖ < y := lt_of_not_ge h
    have := (pow_lt_pow_iff_left₀ hynorm_nonneg hy_nonneg hr.ne').mpr hlt
    rw [hypow, hnormpow] at this
    exact lt_irrefl _ this
  exact le_antisymm hle hge

/-- Total version of the positive root (zero at `r = 0`). -/
def rootOfNat (q r : ℕ) : qbar :=
  if hr : 0 < r then positiveRoot q r hr else 0

@[simp] lemma rootOfNat_eq_positiveRoot {q r : ℕ} (hr : 0 < r) :
    rootOfNat q r = positiveRoot q r hr := by
  unfold rootOfNat
  rw [dite_eq_left hr]

/-- The root-degree atom `q^(1/r) - 1`. -/
def rootLeg (q r : ℕ) : qbar := rootOfNat q r - 1

lemma rootLeg_isIntegral {q r : ℕ} (hr : 0 < r) :
    IsIntegral ℤ (rootLeg q r) := by
  unfold rootLeg
  rw [rootOfNat_eq_positiveRoot hr]
  exact (positiveRoot_isIntegral_int q r hr).sub isIntegral_one

lemma rootLeg_norm_map {q r : ℕ} (hr : 0 < r)
    (σ : qbar →+* ℂ) :
    ‖σ (rootLeg q r)‖ ≤ (q : ℝ) ^ (1 / (r : ℝ)) + 1 := by
  unfold rootLeg
  rw [rootOfNat_eq_positiveRoot hr]
  simp only [map_sub, map_one]
  calc
    ‖σ (positiveRoot q r hr) - 1‖ ≤ ‖σ (positiveRoot q r hr)‖ + ‖(1 : ℂ)‖ :=
      norm_sub_le _ _
    _ = (q : ℝ) ^ (1 / (r : ℝ)) + 1 := by
      rw [positiveRoot_norm_map q r hr σ]
      simp

lemma rootLeg_coe_complex {q r : ℕ} (hr : 0 < r) :
    ((rootLeg q r : qbar) : ℂ) =
      ((((q : ℝ) ^ (1 / (r : ℝ)) : ℝ) : ℂ) - 1) := by
  unfold rootLeg
  rw [rootOfNat_eq_positiveRoot hr]
  simp [positiveRoot_coe]

/-- The bits-scale house bound `log₂(q^(1/r) + 1)`. -/
def rootHouse (q r : ℕ) : ℝ :=
  Real.log ((q : ℝ) ^ (1 / (r : ℝ)) + 1) / Real.log 2

lemma rootHouse_nonneg (q r : ℕ) : 0 ≤ rootHouse q r := by
  unfold rootHouse
  apply div_nonneg
  · apply Real.log_nonneg
    have : 0 ≤ (q : ℝ) ^ (1 / (r : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg q) _
    linarith
  · exact Real.log_nonneg (by norm_num)

/-- Every embedding of `q^(1/r) - 1` has modulus at most `2^(rootHouse q r)`. -/
lemma rootLeg_house {q r : ℕ} (hr : 0 < r) (σ : qbar →+* ℂ) :
    ‖σ (rootLeg q r)‖ ≤ (2 : ℝ) ^ (rootHouse q r) := by
  have hxpos : 0 < (q : ℝ) ^ (1 / (r : ℝ)) + 1 := by
    have := Real.rpow_nonneg (Nat.cast_nonneg q) (1 / (r : ℝ))
    linarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpow : (2 : ℝ) ^ (rootHouse q r) =
      (q : ℝ) ^ (1 / (r : ℝ)) + 1 := by
    unfold rootHouse
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have harg : Real.log 2 * (Real.log ((q : ℝ) ^ (1 / (r : ℝ)) + 1) / Real.log 2) =
        Real.log ((q : ℝ) ^ (1 / (r : ℝ)) + 1) := by
      field_simp [hlog2]
    rw [harg, Real.exp_log hxpos]
  rw [hpow]
  exact rootLeg_norm_map hr σ

/-! ## Split powers and the pair-supported witness -/

/-- Coefficient of `t^j` in `∏ k, (a(i k) + t*b(i k))`. -/
def splitPower {I R : Type} [CommSemiring R]
    (n j : ℕ) (a b : I → R) (i : Fin n → I) : R :=
  (∏ k, (C (a (i k)) + X * C (b (i k)))).coeff j

lemma coeff_prod_affine {I R : Type} [DecidableEq I] [CommSemiring R]
    (s : Finset I) (a b : I → R) (j : ℕ) :
    (∏ k ∈ s, (C (a k) + X * C (b k))).coeff j =
      ∑ t ∈ s.powersetCard j, (∏ k ∈ t, b k) * ∏ k ∈ s \ t, a k := by
  have h : s.powersetCard j = s.powerset.filter (fun t ↦ j = t.card) := by
    ext; simp [eq_comm]
  simp_rw [add_comm (C _) (X * _)]
  rw [Finset.prod_add, finsetSum_coeff, h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc,
    ← _root_.map_prod C, ← _root_.map_prod C, ← _root_.map_mul C,
    mul_comm, coeff_C_mul_X_pow]

lemma splitPower_sum {I R : Type} [CommSemiring R]
    (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (∏ k ∈ s, b (i k)) * ∏ k ∈ (Finset.univ : Finset (Fin n)) \ s, a (i k) := by
  classical
  exact coeff_prod_affine Finset.univ (a ∘ i) (b ∘ i) j

lemma splitPower_two_one {I R : Type} [CommSemiring R]
    (a b : I → R) (i0 i1 : I) :
    splitPower 2 1 a b ![i0, i1] = a i0 * b i1 + b i0 * a i1 := by
  classical
  rw [splitPower_sum]
  have hset : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by
    decide
  rw [hset]
  have h0 : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by decide
  have h1 : (Finset.univ \ ({1} : Finset (Fin 2))) = {0} := by decide
  rw [Finset.sum_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1})]
  rw [h0, h1]
  simp
  ring

/-- Integral pairing with a split power. -/
def splitDot {I R : Type} [Fintype I] [CommRing R] {n : ℕ}
    (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) : R :=
  ∑ i : Fin n → I, (f i : R) * splitPower n j a b i

/-- Index type `Q ⊕ P ⊕ {1}` from MA4. -/
abbrev MA4Index (Q P : Type) := Q ⊕ P ⊕ Unit

def ma4Q {Q P : Type} (q : Q) : MA4Index Q P := Sum.inl q
def ma4P {Q P : Type} (p : P) : MA4Index Q P := Sum.inr (Sum.inl p)
def ma4One (Q P : Type) : MA4Index Q P := Sum.inr (Sum.inr ())

/-- `a_r` on the three-way index type. -/
def rootA {Q P : Type} (qval : Q → ℕ) (r : ℕ) : MA4Index Q P → qbar
  | Sum.inl q => rootLeg (qval q) r
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 1

/-- `b_r` on the three-way index type. -/
def rootB {Q P : Type} (pval : P → ℕ) (r : ℕ) : MA4Index Q P → qbar
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl p) => rootLeg (pval p) r
  | Sum.inr (Sum.inr _) => 0

/-- Integer functional supported on the canonical `(Q q, P p)` tuples. -/
def pairWeight {Q P : Type} [Fintype Q] [Fintype P]
    (F : Q → P → ℤ) (i : Fin 2 → MA4Index Q P) : ℤ := by
  classical
  exact ∑ q : Q, ∑ p : P, if i = ![ma4Q q, ma4P p] then F q p else 0

/-- On a canonical support tuple, the first split power is the product of the
two root-degree atoms. -/
lemma splitPower_rootPair {Q P : Type} {qval : Q → ℕ} {pval : P → ℕ}
    (r : ℕ) (q : Q) (p : P) :
    splitPower 2 1 (rootA qval r) (rootB pval r) ![ma4Q q, ma4P p] =
      rootLeg (qval q) r * rootLeg (pval p) r := by
  rw [splitPower_two_one]
  simp [rootA, rootB, ma4Q, ma4P]

/-- The supported witness computes the double sum `A_r` from MA4. -/
lemma splitDot_pairWeight {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ) (r : ℕ) :
    splitDot (pairWeight F) 1 (rootA qval r) (rootB pval r) =
      ∑ q : Q, ∑ p : P,
        (F q p : qbar) * (rootLeg (qval q) r * rootLeg (pval p) r) := by
  classical
  unfold splitDot pairWeight
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (![ma4Q q, ma4P p])]
  · simp [splitPower_rootPair]
  · intro i _ hi
    simp [hi]
  · intro h
    simp at h

/-! ## The exact `r²` bridge limit -/

lemma tendsto_nat_inv_nhdsGT_zero :
    Tendsto (fun r : ℕ => ((r : ℝ)⁻¹)) atTop (𝓝[>] 0) := by
  have h0 : Tendsto (fun r : ℕ => ((r : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
    have hnat : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact hnat.inv_tendsto_atTop
  rw [tendsto_nhdsWithin_iff]
  refine ⟨h0, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  simp only [Set.mem_Ioi]
  positivity

/-- `r * (x^(1/r) - 1) → log x` for fixed `x > 0`. -/
lemma tendsto_nat_mul_rpow_sub_one_log {x : ℝ} (hx : 0 < x) :
    Tendsto (fun r : ℕ => (r : ℝ) * (x ^ (1 / (r : ℝ)) - 1))
      atTop (𝓝 (Real.log x)) := by
  have hcomp := (tendsto_rpow_sub_one_log hx).comp tendsto_nat_inv_nhdsGT_zero
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  simp only [Function.comp_apply]
  rw [inv_inv, one_div]

/-- Double-sum bridge sum `A_r`. -/
def rootBridgeSum {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ) (r : ℕ) : ℝ :=
  ∑ q : Q, ∑ p : P,
    (F q p : ℝ) *
      (((qval q : ℝ) ^ (1 / (r : ℝ)) - 1) *
       ((pval p : ℝ) ^ (1 / (r : ℝ)) - 1))

/-- Limiting double sum `T^× = Σ f(q,p) log q log p`. -/
def rootBridgeLimit {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ) : ℝ :=
  ∑ q : Q, ∑ p : P,
    (F q p : ℝ) * Real.log (qval q) * Real.log (pval p)

lemma tendsto_finset_sum' {ι β : Type} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {a : ι → β}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun r : ℕ => ∑ i ∈ s, f i r) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      have hx' := h x (Finset.mem_insert_self x s)
      have ih' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact hx'.add ih'

/-- The MA4 bridge limit: `r² A_r → T^×`. -/
theorem rootBridge_tendsto {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ)
    (hq : ∀ q, 0 < qval q) (hp : ∀ p, 0 < pval p) :
    Tendsto (fun r : ℕ => (r : ℝ) ^ 2 * rootBridgeSum qval pval F r)
      atTop (𝓝 (rootBridgeLimit qval pval F)) := by
  have hterm (q : Q) (p : P) :
      Tendsto (fun r : ℕ =>
        (F q p : ℝ) *
          (((r : ℝ) * ((qval q : ℝ) ^ (1 / (r : ℝ)) - 1)) *
           ((r : ℝ) * ((pval p : ℝ) ^ (1 / (r : ℝ)) - 1))))
        atTop (𝓝 ((F q p : ℝ) * Real.log (qval q) * Real.log (pval p))) := by
    have h1 := tendsto_nat_mul_rpow_sub_one_log
      (show (0 : ℝ) < (qval q : ℝ) by exact_mod_cast hq q)
    have h2 := tendsto_nat_mul_rpow_sub_one_log
      (show (0 : ℝ) < (pval p : ℝ) by exact_mod_cast hp p)
    have h12 := h1.mul h2
    have hc := (tendsto_const_nhds (x := (F q p : ℝ))).mul h12
    simpa [mul_assoc] using hc
  have hfun : (fun r : ℕ => (r : ℝ) ^ 2 * rootBridgeSum qval pval F r) =
      fun r : ℕ => ∑ q : Q, ∑ p : P,
        (F q p : ℝ) *
          (((r : ℝ) * ((qval q : ℝ) ^ (1 / (r : ℝ)) - 1)) *
           ((r : ℝ) * ((pval p : ℝ) ^ (1 / (r : ℝ)) - 1))) := by
    funext r
    unfold rootBridgeSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hfun]
  have hsumQ : Tendsto
      (fun r : ℕ => ∑ q : Q, ∑ p : P,
        (F q p : ℝ) *
          (((r : ℝ) * ((qval q : ℝ) ^ (1 / (r : ℝ)) - 1)) *
           ((r : ℝ) * ((pval p : ℝ) ^ (1 / (r : ℝ)) - 1))))
      atTop (𝓝 (∑ q : Q, ∑ p : P,
        (F q p : ℝ) * Real.log (qval q) * Real.log (pval p))) := by
    apply tendsto_finset_sum' Finset.univ
    intro q _
    apply tendsto_finset_sum' Finset.univ
    intro p _
    exact hterm q p
  exact hsumQ

/-- The algebraic `splitDot` bridge is the real sum `A_r` after coercion to
`ℂ`. -/
lemma rootBridgeSum_eq_splitDot_map {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ) {r : ℕ} (hr : 0 < r) :
    rootBridgeSum qval pval F r =
      Complex.re (((splitDot (pairWeight F) 1 (rootA qval r) (rootB pval r) : qbar) : ℂ)) := by
  classical
  rw [splitDot_pairWeight]
  have hcomplex :
      ((∑ q : Q, ∑ p : P,
        (F q p : qbar) * (rootLeg (qval q) r * rootLeg (pval p) r) : qbar) : ℂ) =
      ((rootBridgeSum qval pval F r : ℝ) : ℂ) := by
    rw [rootBridgeSum]
    simp [rootLeg_coe_complex hr]
  rw [hcomplex, Complex.ofReal_re]


/-- The bridge in MA4's `splitDot` form:
`r² · Re(cast(splitDot f 1 a_r b_r)) → T^×`. -/
theorem splitDot_root_bridge_tendsto {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ)
    (hq : ∀ q, 0 < qval q) (hp : ∀ p, 0 < pval p) :
    Tendsto (fun r : ℕ => (r : ℝ) ^ 2 *
      Complex.re (((splitDot (pairWeight F) 1 (rootA qval r) (rootB pval r) : qbar) : ℂ)))
      atTop (𝓝 (rootBridgeLimit qval pval F)) := by
  have h := rootBridge_tendsto qval pval F hq hp
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hrpos : 0 < r := by omega
  rw [rootBridgeSum_eq_splitDot_map qval pval F hrpos]

/-! ## Sharp budget arithmetic from MA4 §2 -/

/-- The Archimedean budget rearrangement: the format lower bound and the
allowed-size upper bound force the stated multiplicity-gain lower bound. -/
theorem ma4_sharp_gain_inequality
    {N r D F H P n θ θ' : ℝ}
    (_hN : 0 < N)
    (hformat :
      2 * (Real.log N - Real.log (Real.log N) - Real.log 2) ≤ n * D)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hn : 0 < n)
    (hstep :
      n * (D + F + 4 + H - (θ' - θ) * P) ≤ Real.log N - 2 * Real.log r) :
    Real.log N + 2 * Real.log r - 2 * Real.log (Real.log N) - 2 * Real.log 2 ≤
      (θ' - θ) * P * n := by
  have hgain :
      n * D + n * (F + 4 + H) - (Real.log N - 2 * Real.log r) ≤
        (θ' - θ) * P * n := by
    nlinarith [hstep]
  have hF4H : 0 ≤ n * (F + 4 + H) := by positivity
  nlinarith

/-- In terms of the multiplicity parameters, the format bound reads
`2(log N − log log N − log 2) ≤ nD`; this convenience lemma records the
rearranged lower bound with the `4` and `H,F ≥ 0` terms absorbed. -/
theorem ma4_gain_lower_bound_from_step
    {N r D F H P n θ θ' : ℝ}
    (hN : 0 < N)
    (hformat :
      2 * (Real.log N - Real.log (Real.log N) - Real.log 2) ≤ n * D)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hn : 0 < n)
    (hstep :
      n * (D + F + 4 + H - (θ' - θ) * P) ≤ Real.log N - 2 * Real.log r) :
    Real.log N + 2 * Real.log r - 2 * Real.log (Real.log N) - 2 * Real.log 2 ≤
      (θ' - θ) * P * n :=
  ma4_sharp_gain_inequality hN hformat hF hH hn hstep

end

end B1B1Port.MA4

namespace B1B1Port.MA5

open Polynomial Filter B1B1Port.MA4
open scoped Topology BigOperators

noncomputable section

/-! ## House normalization correction — MA5 §1 -/

/-- Uniform bits house bound: `B ≤ 1 + (log₂ N)/r` for `1 ≤ q ≤ N`. -/
lemma rootHouse_le_one_add_log_div {N q r : ℕ} (hN : 1 ≤ N) (hqN : q ≤ N)
    (hr : 0 < r) :
    rootHouse q r ≤ 1 + Real.log (N : ℝ) / ((r : ℝ) * Real.log 2) := by
  let x : ℝ := (q : ℝ) ^ (1 / (r : ℝ))
  let y : ℝ := (N : ℝ) ^ (1 / (r : ℝ))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx_nonneg : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hNpos _
  have hxy : x ≤ y :=
    Real.rpow_le_rpow (Nat.cast_nonneg q) (by exact_mod_cast hqN) (by positivity)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1_le_y : 1 ≤ y := Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hsum_le : x + 1 ≤ 2 * y := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  have hlog_le : Real.log (x + 1) ≤ Real.log (2 * y) :=
    Real.log_le_log hx1_pos hsum_le
  have hlog_rhs : Real.log (2 * y) =
      Real.log 2 + (1 / (r : ℝ)) * Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hy_pos)]
    rw [show y = (N : ℝ) ^ (1 / (r : ℝ)) from rfl]
    rw [Real.log_rpow hNpos]
  have hlog_le' : Real.log (x + 1) ≤
      Real.log 2 + (1 / (r : ℝ)) * Real.log (N : ℝ) := hlog_le.trans_eq hlog_rhs
  unfold rootHouse
  calc
    Real.log ((q : ℝ) ^ (1 / (r : ℝ)) + 1) / Real.log 2
        ≤ (Real.log 2 + (1 / (r : ℝ)) * Real.log (N : ℝ)) / Real.log 2 := by
          exact div_le_div_of_nonneg_right hlog_le' hlog2pos.le
    _ = 1 + Real.log (N : ℝ) / ((r : ℝ) * Real.log 2) := by
          field_simp [hlog2pos.ne']

/-! ## Degree eligibility and assembler constraints — MA5 §2 -/

/-- The assembler rate inequality forces `θ' < 1/4`. -/
lemma assembler_theta'_lt_quarter {d g θ' : ℝ}
    (hd : 1 ≤ d) (hgd : g ≤ d) (hθ' : 0 < θ')
    (hrate : 2 * d * θ' + 400 * Real.sqrt θ' ≤ g / 2) :
    θ' < 1 / 4 := by
  have hsqrt : 0 < Real.sqrt θ' := Real.sqrt_pos.mpr hθ'
  have hdpos : 0 < d := by linarith
  have hstrict : 2 * d * θ' < d / 2 := by linarith
  have : 2 * θ' < 1 / 2 := by
    -- divide by d > 0
    nlinarith [mul_lt_mul_of_pos_left hstrict (inv_pos.mpr hdpos)]
  linarith

/-- Degree-one eligibility (`1 ≤ θ n`) and the higher-order bound
(`θ' < 1/4`) cap the available gain gap. -/
lemma theta_gap_lt {n θ θ' : ℝ} (hn : 0 < n) (hdeg : 1 ≤ θ * n)
    (hθ' : θ' < 1 / 4) :
    (θ' - θ) * n < n / 4 - 1 := by
  have hθ'n : θ' * n < n / 4 := by
    have := mul_lt_mul_of_pos_right hθ' hn
    linarith
  nlinarith

/-- Positive gain under degree-one eligibility and `θ' < 1/4` forces `n > 4`. -/
lemma n_gt_four_of_positive_gain {n θ θ' : ℝ} (hn : 0 < n)
    (hdeg : 1 ≤ θ * n) (hθ' : θ' < 1 / 4) (hgap : θ < θ') :
    4 < n := by
  by_contra h
  have hnle : n ≤ 4 := le_of_not_gt h
  have hlt := theta_gap_lt (θ := θ) (θ' := θ') hn hdeg hθ'
  have hcoefpos : 0 < (θ' - θ) * n :=
    mul_pos (sub_pos.mpr hgap) hn
  have hle : n / 4 - 1 ≤ 0 := by linarith
  linarith

/-! ## Corrected necessary proximity budget — MA5 §3 -/

/-- Under degree eligibility and the assembler bound, the gain condition forces
`P > 4 L_N / (n - 4)` for `n > 4`. -/
lemma corrected_proximity_budget {L_N θ θ' P n : ℝ}
    (hL : 0 < L_N) (hn : 4 < n) (hdeg : 1 ≤ θ * n)
    (hθ' : θ' < 1 / 4) (hgap : θ < θ')
    (hgain : L_N ≤ (θ' - θ) * P * n) :
    4 * L_N / (n - 4) < P := by
  have hnpos : 0 < n := by linarith
  have hcoefpos : 0 < θ' - θ := sub_pos.mpr hgap
  have hcoefnpos : 0 < (θ' - θ) * n := mul_pos hcoefpos hnpos
  have hPpos : 0 < P := by
    by_contra hP
    have hPle : P ≤ 0 := le_of_not_gt hP
    have : (θ' - θ) * P * n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hcoefpos.le hPle) hnpos.le
    linarith
  have hgap_lt := theta_gap_lt (θ := θ) (θ' := θ') hnpos hdeg hθ'
  have hprod_lt : (θ' - θ) * P * n < (n / 4 - 1) * P := by
    have := mul_lt_mul_of_pos_right hgap_lt hPpos
    nlinarith
  have hL_lt : L_N < (n / 4 - 1) * P := hgain.trans_lt hprod_lt
  have hden : 0 < n - 4 := by linarith
  rw [div_lt_iff₀ hden]
  nlinarith

/-! ## Polynomial-factor test for the general split-power readout — MA5 §4 -/

/-- `h₁(u) = splitDot f 1 (a + u e) b` as a polynomial in `u`. -/
def h1Poly {I S : Type} [Fintype I] [CommRing S] {n : ℕ}
    (f : (Fin n → I) → ℤ) (a e b : I → S) : S[X] :=
  splitDot (R := S[X]) f 1
    (fun i => C (a i) + X * C (e i))
    (fun i => C (b i))

private lemma natDegree_sum_le_of_forall {ι S : Type} [Semiring S]
    (s : Finset ι) (g : ι → S[X]) {B : ℕ}
    (h : ∀ i ∈ s, (g i).natDegree ≤ B) :
    (∑ i ∈ s, g i).natDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact (natDegree_add_le _ _).trans
        (max_le (h x (Finset.mem_insert_self x s))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma linear_poly_natDegree_le_one {S : Type} [Semiring S] [Nontrivial S] (c e : S) :
    (C c + X * C e : S[X]).natDegree ≤ 1 := by
  have hC : (C c : S[X]).natDegree ≤ 1 := by rw [natDegree_C]; omega
  have hmul : (X * C e : S[X]).natDegree ≤ 1 := by
    calc
      (X * C e : S[X]).natDegree ≤ X.natDegree + (C e).natDegree := natDegree_mul_le
      _ = 1 := by simp [natDegree_X, natDegree_C]
  exact (natDegree_add_le _ _).trans (max_le hC hmul)

/-- The general split-power readout `h₁` has degree at most `n - 1` in `u`. -/
lemma h1Poly_natDegree_le {I S : Type} [Fintype I] [CommRing S] [Nontrivial S]
    {n : ℕ} (f : (Fin n → I) → ℤ) (a e b : I → S) :
    (h1Poly f a e b).natDegree ≤ n - 1 := by
  classical
  unfold h1Poly splitDot
  apply natDegree_sum_le_of_forall
  intro i _
  have hsingle : ((f i : S[X]) * splitPower n 1
      (fun i => C (a i) + X * C (e i)) (fun i => C (b i)) i).natDegree ≤ n - 1 := by
    rw [splitPower_sum]
    have hsp : (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 1,
        (∏ k ∈ s, C (b (i k))) *
          ∏ k ∈ (Finset.univ : Finset (Fin n)) \ s,
            (C (a (i k)) + X * C (e (i k)))).natDegree ≤ n - 1 := by
      apply natDegree_sum_le_of_forall
      intro s hs
      have hs_card : s.card = 1 := (Finset.mem_powersetCard.mp hs).2
      let p : S[X] := ∏ k ∈ s, C (b (i k))
      let q : S[X] :=
        ∏ k ∈ (Finset.univ : Finset (Fin n)) \ s,
          (C (a (i k)) + X * C (e (i k)))
      change (p * q).natDegree ≤ n - 1
      have hp : p.natDegree ≤ 0 := by
        calc
          p.natDegree ≤ ∑ k ∈ s, (C (b (i k)) : S[X]).natDegree := natDegree_prod_le _ _
          _ = 0 := by simp [natDegree_C]
      have hq : q.natDegree ≤ n - 1 := by
        calc
          q.natDegree ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)) \ s,
              (C (a (i k)) + X * C (e (i k))).natDegree := natDegree_prod_le _ _
          _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin n)) \ s, (1 : ℕ) := by
              apply Finset.sum_le_sum
              intro k hk
              exact linear_poly_natDegree_le_one (a (i k)) (e (i k))
          _ = ((Finset.univ : Finset (Fin n)) \ s).card := by simp
          _ = n - 1 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ s),
                Finset.card_univ, Fintype.card_fin, hs_card]
      calc
        (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
        _ ≤ 0 + (n - 1) := Nat.add_le_add hp hq
        _ = n - 1 := by omega
    calc
      ((f i : S[X]) * (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 1,
        (∏ k ∈ s, C (b (i k))) *
          ∏ k ∈ (Finset.univ : Finset (Fin n)) \ s,
            (C (a (i k)) + X * C (e (i k))))).natDegree
          ≤ (f i : S[X]).natDegree +
              (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 1,
                (∏ k ∈ s, C (b (i k))) *
                  ∏ k ∈ (Finset.univ : Finset (Fin n)) \ s,
                    (C (a (i k)) + X * C (e (i k)))).natDegree := natDegree_mul_le
      _ ≤ 0 + (n - 1) := by
          have hfdeg : (f i : S[X]).natDegree = 0 := natDegree_intCast (f i)
          rw [hfdeg]
          exact Nat.add_le_add_left hsp 0
      _ = n - 1 := by omega
  exact hsingle

/-- Vanishing of the first `R` Hasse derivatives at `-1` is equivalent to
divisibility of `h₁` by `(1 + X)^R`. -/
lemma X_add_one_pow_dvd_of_hasseDeriv_eval_neg_one
    {S : Type} [CommRing S] (h : S[X]) (R : ℕ)
    (hvan : ∀ k < R, (hasseDeriv k h).eval (-1) = 0) :
    (X + 1) ^ R ∣ h := by
  have hiff := Polynomial.X_sub_C_pow_dvd_iff (p := h) (t := (-1 : S)) (n := R)
  have hsub : X - C (-1 : S) = X + 1 := by
    rw [map_neg, map_one]
    ring
  rw [hsub] at hiff
  rw [hiff, Polynomial.X_pow_dvd_iff]
  intro d hd
  have ht := Polynomial.taylor_coeff (-1 : S) h d
  rw [Polynomial.taylor_apply] at ht
  rw [ht]
  exact hvan d hd

/-- Affine exception: a nonzero polynomial of degree at most one divisible by
`(1 + X)^R` forces `R ≤ 1`. -/
lemma affine_factor_dvd_degree_le_one {S : Type} [CommRing S] [Nontrivial S]
    [NoZeroDivisors S] {h : S[X]} {R : ℕ}
    (hdeg : h.natDegree ≤ 1) (hdvd : (X + 1) ^ R ∣ h) (hne : h ≠ 0) :
    R ≤ 1 := by
  have hx1_ne : (X + 1 : S[X]) ≠ 0 := by
    intro hz
    have := congrArg (Polynomial.eval (0 : S)) hz
    simp at this
  have hdvddeg : ((X + 1) ^ R : S[X]).natDegree ≤ h.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hne
  have hdegpow : ((X + 1) ^ R : S[X]).natDegree = R := by
    rw [natDegree_pow]
    have hdegx : (X + 1 : S[X]).natDegree = 1 := by
      simp
    rw [hdegx, mul_one]
  rw [hdegpow] at hdvddeg
  omega

/-! ## Uniform two-variable diagonal criterion — MA5 §6 -/

/-- Pointwise diagonal triangle estimate. -/
lemma diagonal_abs_bound {F T η N : ℝ}
    (h1 : |F - T| ≤ η * N / 2) (h2 : |F| ≤ η * N / 2) :
    |T| ≤ η * N := by
  have h : |T| ≤ |T - F| + |F| := by
    calc
      |T| = |(T - F) + F| := by ring_nf
      _ ≤ |T - F| + |F| := abs_add_le _ _
  have htf : |T - F| = |F - T| := abs_sub_comm T F
  linarith

/-- Diagonal criterion for a sequence of two-variable approximants. -/
def DiagonalCriterion (F : ℕ → ℕ → ℝ) (T : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ r : ℕ, |F N r - T N| ≤ η * (N : ℝ) / 2 ∧
      |F N r| ≤ η * (N : ℝ) / 2

theorem littleO_of_diagonalCriterion {F : ℕ → ℕ → ℝ} {T : ℕ → ℝ}
    (h : DiagonalCriterion F T) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |T N| ≤ η * (N : ℝ) := by
  intro η hη
  obtain ⟨N₀, hN₀⟩ := h η hη
  refine ⟨N₀, ?_⟩
  intro N hN
  obtain ⟨r, hr1, hr2⟩ := hN₀ N hN
  exact diagonal_abs_bound hr1 hr2

/-- Uniform two-variable criterion: if `|F N r| ≤ η N` uniformly for
`N ≥ N₀(η)` and `r ≥ r₀(η)`, then the limit `T N` is also `≤ η N`. -/
theorem littleO_of_uniform_two_variable {F : ℕ → ℕ → ℝ} {T : ℕ → ℝ}
    (hlim : ∀ N : ℕ, Tendsto (fun r : ℕ => F N r) atTop (𝓝 (T N)))
    (huniform : ∀ η : ℝ, 0 < η → ∃ N₀ R₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ r : ℕ, R₀ ≤ r →
        |F N r| ≤ η * (N : ℝ)) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |T N| ≤ η * (N : ℝ) := by
  intro η hη
  obtain ⟨N₀, R₀, h⟩ := huniform (η / 2) (by positivity)
  refine ⟨N₀, ?_⟩
  intro N hN
  have hbound : |T N| ≤ (η / 2) * (N : ℝ) := by
    apply le_of_tendsto (hlim N).abs
    filter_upwards [eventually_ge_atTop R₀] with r hr
    simpa [abs_abs] using h N hN r hr
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hhalf : (η / 2) * (N : ℝ) ≤ η * (N : ℝ) := by nlinarith
  linarith

end

end B1B1Port.MA5

namespace B1B1Port.MA6

open Polynomial Filter B1B1Port.MA4
open scoped Topology BigOperators

noncomputable section

/-! ## The permutation-invariant ordered support and padding probe -/

/-- All ordered tuples with `Q q` in position `k`, `P p` in position `l`,
and the unit coordinate elsewhere. -/
def orderedTuple {Q P : Type} (n : ℕ) (q : Q) (p : P)
    (k l : Fin n) : Fin n → MA4Index Q P :=
  fun t => if t = k then ma4Q q else if t = l then ma4P p else ma4One Q P

/-- Coefficient placed on an ordered tuple parameter: only distinct ordered
position pairs receive the weight `F q p`. -/
def orderedPairCoeff {Q P : Type} (n : ℕ) (F : Q → P → ℤ)
    (x : Q × P × Fin n × Fin n) : ℤ :=
  if x.2.2.1 ≠ x.2.2.2 then F x.1 x.2.1 else 0

/-- The full permutation-invariant ordered-pair weight. -/
def orderedPairWeight {Q P : Type} [Fintype Q] [Fintype P] (n : ℕ)
    (F : Q → P → ℤ) (i : Fin n → MA4Index Q P) : ℤ := by
  classical
  exact ∑ x : Q × P × Fin n × Fin n,
    if i = orderedTuple n x.1 x.2.1 x.2.2.1 x.2.2.2
      then orderedPairCoeff n F x else 0

/-- Generic delta-weight formula for `splitDot`. -/
private lemma splitDot_of_delta {A I R : Type} [Fintype A] [Fintype I]
    [DecidableEq I] [CommRing R]
    {n : ℕ} (coeff : A → ℤ) (target : A → Fin n → I)
    (j : ℕ) (a b : I → R) :
    splitDot (R := R)
        (fun i => ∑ x : A, if i = target x then coeff x else 0) j a b =
      ∑ x : A, (coeff x : R) * splitPower n j a b (target x) := by
  classical
  unfold splitDot
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (target x)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    simp at h

-- Specialized version with the MA4 index type.
lemma splitDot_orderedPairWeight_ma4 {Q P R : Type}
    [Fintype Q] [Fintype P] [CommRing R] {n : ℕ}
    (F : Q → P → ℤ) (j : ℕ) (a b : MA4Index Q P → R) :
    splitDot (orderedPairWeight n F) j a b =
      ∑ q : Q, ∑ p : P, ∑ k : Fin n, ∑ l : Fin n,
        if k ≠ l then
          (F q p : R) * splitPower n j a b (orderedTuple n q p k l)
        else 0 := by
  classical
  have hdelta :
      splitDot (orderedPairWeight n F) j a b =
        ∑ x : Q × P × Fin n × Fin n,
          (orderedPairCoeff n F x : R) *
            splitPower n j a b (orderedTuple n x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    apply splitDot_of_delta (A := Q × P × Fin n × Fin n)
      (I := MA4Index Q P) (R := R)
      (coeff := orderedPairCoeff n F)
      (target := fun x => orderedTuple n x.1 x.2.1 x.2.2.1 x.2.2.2)
  rw [hdelta]
  -- Flatten the product type sums and expand the coefficient.
  simp only [Fintype.sum_prod_type, orderedPairCoeff]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  by_cases hkl : k ≠ l
  · simp [hkl]
  · simp [hkl]

/-- The padding perturbation `e(1)=1`, `e(Q)=e(P)=0`. -/
def padE (Q P : Type) : MA4Index Q P → qbar
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 1

/-- Perturbed first leg `a + u e`. -/
def rootAWithPad {Q P : Type} (qval : Q → ℕ) (r : ℕ) (u : qbar) :
    MA4Index Q P → qbar :=
  fun i => rootA qval r i + u * padE Q P i

/-- First leg of the full family `a - e`. -/
def rootAMinusE {Q P : Type} (qval : Q → ℕ) (r : ℕ) :
    MA4Index Q P → qbar :=
  fun i => rootA qval r i - padE Q P i

/-- Direction of the full family `b + t e`. -/
def rootBPlusTE {Q P : Type} (pval : P → ℕ) (r : ℕ) (t : qbar) :
    MA4Index Q P → qbar :=
  fun i => rootB pval r i + t * padE Q P i

/-! ## Product factorization on an ordered support tuple -/

lemma prod_orderedTuple {Q P R : Type} [CommMonoid R] (n : ℕ)
    (q : Q) (p : P) (k l : Fin n) (hkl : k ≠ l)
    (f : MA4Index Q P → R) :
    (∏ t : Fin n, f (orderedTuple n q p k l t)) =
      f (ma4Q q) * f (ma4P p) * f (ma4One Q P) ^ (n - 2) := by
  classical
  let g : Fin n → R := fun t => f (orderedTuple n q p k l t)
  have hsub : ({k, l} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hprod := Finset.prod_sdiff hsub (f := g)
  have hpair : (∏ x ∈ ({k, l} : Finset (Fin n)), g x) =
      f (ma4Q q) * f (ma4P p) := by
    rw [Finset.prod_pair hkl]
    have hk : g k = f (ma4Q q) := by
      simp [g, orderedTuple]
    have hl : g l = f (ma4P p) := by
      simp [g, orderedTuple, hkl.symm]
    rw [hk, hl]
  have hrest : (∏ x ∈ (Finset.univ \ ({k, l} : Finset (Fin n))), g x) =
      f (ma4One Q P) ^ (n - 2) := by
    have hconst : ∀ x ∈ (Finset.univ \ ({k, l} : Finset (Fin n))),
        g x = f (ma4One Q P) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and] at hx
      have hxk : x ≠ k := fun h => hx (Or.inl h)
      have hxl : x ≠ l := fun h => hx (Or.inr h)
      simp [g, orderedTuple, hxk, hxl]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hkl]
  rw [← hprod, hrest, hpair]
  exact mul_comm _ _

/-- Counting ordered distinct position pairs in `Fin n × Fin n`. -/
lemma sum_fin_ne (n : ℕ) (x : qbar) :
    (∑ k : Fin n, ∑ l : Fin n, if k ≠ l then x else 0) =
      (n : qbar) * ((n - 1 : ℕ) : qbar) * x := by
  have hinner (k : Fin n) :
      (∑ l : Fin n, if k ≠ l then x else 0) = ((n - 1 : ℕ) : qbar) * x := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Finset.filter_ne Finset.univ k,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  calc
    (∑ k : Fin n, ∑ l : Fin n, if k ≠ l then x else 0)
        = ∑ _k : Fin n, ((n - 1 : ℕ) : qbar) * x := by
          apply Finset.sum_congr rfl
          intro k _
          exact hinner k
    _ = (n : qbar) * (((n - 1 : ℕ) : qbar) * x) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = (n : qbar) * ((n - 1 : ℕ) : qbar) * x := by ring

/-! ## Coefficient evaluation helpers -/

lemma coeff_one_padProduct {R : Type} [CommRing R] (α β c : R) (m : ℕ) :
    ((C α) * (1 + X * C β) * (C c) ^ m).coeff 1 = α * β * c ^ m := by
  have hpoly : (C α) * (1 + X * C β) * (C c) ^ m =
      C (α * c ^ m) + C (α * β * c ^ m) * X := by
    rw [show (C c : R[X]) ^ m = C (c ^ m) by rw [Polynomial.C_pow]]
    rw [show Polynomial.C (α * c ^ m) =
        Polynomial.C α * Polynomial.C (c ^ m) by rw [Polynomial.C_mul]]
    rw [show Polynomial.C (α * β * c ^ m) =
        Polynomial.C α * Polynomial.C β * Polynomial.C (c ^ m) by
          rw [show α * β * c ^ m = (α * β) * c ^ m by ring,
            Polynomial.C_mul, Polynomial.C_mul]]
    ring
  rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

lemma coeff_fullFamilyProduct {R : Type} [CommRing R] (α β t : R) (n j : ℕ) (hn : 2 ≤ n) :
    ((C α) * (1 + X * C β) * (X * C t) ^ (n - 2)).coeff j =
      if j = n - 2 then α * t ^ (n - 2)
      else if j = n - 1 then α * β * t ^ (n - 2) else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hnm2 : m + 2 - 2 = m := by omega
  have hnm1 : m + 2 - 1 = m + 1 := by omega
  rw [hnm2, hnm1]
  have hpoly : (C α) * (1 + X * C β) * (X * C t) ^ m =
      C (α * t ^ m) * X ^ m + C (α * β * t ^ m) * X ^ (m + 1) := by
    rw [mul_pow, show (C t : R[X]) ^ m = C (t ^ m) by rw [Polynomial.C_pow]]
    rw [show (X : R[X]) ^ (m + 1) = X ^ m * X by rw [pow_succ]]
    rw [show Polynomial.C (α * t ^ m) =
        Polynomial.C α * Polynomial.C (t ^ m) by rw [Polynomial.C_mul]]
    rw [show Polynomial.C (α * β * t ^ m) =
        Polynomial.C α * Polynomial.C β * Polynomial.C (t ^ m) by
          rw [show α * β * t ^ m = (α * β) * t ^ m by ring,
            Polynomial.C_mul, Polynomial.C_mul]]
    ring
  rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h1 : j = m
  · simp [h1]
  · by_cases h2 : j = m + 1
    · simp [h2]
    · simp [h1, h2]

/-! ## Exact MA6 readout identities -/

lemma splitPower_pad_perturbation {Q P : Type} {qval : Q → ℕ} {pval : P → ℕ}
    (r n : ℕ) (_hn : 2 ≤ n) (_q q' : Q) (_p p' : P) (k l : Fin n) (hkl : k ≠ l)
    (u : qbar) :
    splitPower n 1 (rootAWithPad qval r u) (rootB pval r)
        (orderedTuple n q' p' k l) =
      rootLeg (qval q') r * rootLeg (pval p') r * (1 + u) ^ (n - 2) := by
  unfold splitPower
  rw [prod_orderedTuple n q' p' k l hkl
    (f := fun i => C (rootAWithPad qval r u i) + X * C (rootB pval r i))]
  have hQ : C (rootAWithPad qval r u (ma4Q (P := P) q')) +
      X * C (rootB pval r (ma4Q (P := P) q')) = C (rootLeg (qval q') r) := by
    simp [rootAWithPad, rootA, rootB, padE, ma4Q]
  have hP : C (rootAWithPad qval r u (ma4P (Q := Q) p')) +
      X * C (rootB pval r (ma4P (Q := Q) p')) =
      (1 : qbar[X]) + X * C (rootLeg (pval p') r) := by
    simp [rootAWithPad, rootA, rootB, padE, ma4P]
  have hO : C (rootAWithPad qval r u (ma4One Q P)) +
      X * C (rootB pval r (ma4One Q P)) = C (1 + u) := by
    simp [rootAWithPad, rootA, rootB, padE, ma4One]
  rw [hQ, hP, hO]
  exact coeff_one_padProduct _ _ _ _

lemma splitPower_full_family {Q P : Type} {qval : Q → ℕ} {pval : P → ℕ}
    (r n j : ℕ) (hn : 2 ≤ n) (q' : Q) (p' : P) (k l : Fin n) (hkl : k ≠ l)
    (t : qbar) :
    splitPower n j (rootAMinusE qval r) (rootBPlusTE pval r t)
        (orderedTuple n q' p' k l) =
      if j = n - 2 then rootLeg (qval q') r * t ^ (n - 2)
      else if j = n - 1 then
        rootLeg (qval q') r * rootLeg (pval p') r * t ^ (n - 2)
      else 0 := by
  unfold splitPower
  rw [prod_orderedTuple n q' p' k l hkl
    (f := fun i => C (rootAMinusE qval r i) + X * C (rootBPlusTE pval r t i))]
  have hQ : C (rootAMinusE qval r (ma4Q (P := P) q')) +
      X * C (rootBPlusTE pval r t (ma4Q (P := P) q')) = C (rootLeg (qval q') r) := by
    simp [rootAMinusE, rootBPlusTE, rootA, rootB, padE, ma4Q]
  have hP : C (rootAMinusE qval r (ma4P (Q := Q) p')) +
      X * C (rootBPlusTE pval r t (ma4P (Q := Q) p')) =
      (1 : qbar[X]) + X * C (rootLeg (pval p') r) := by
    simp [rootAMinusE, rootBPlusTE, rootA, rootB, padE, ma4P]
  have hO : C (rootAMinusE qval r (ma4One Q P)) +
      X * C (rootBPlusTE pval r t (ma4One Q P)) = X * C t := by
    simp [rootAMinusE, rootBPlusTE, rootA, rootB, padE, ma4One]
  rw [hQ, hP, hO]
  exact coeff_fullFamilyProduct _ _ _ _ _ hn

/-- Factor a scalar out of a double sum. -/
private lemma sum_qp_const_mul {Q P : Type} [Fintype Q] [Fintype P]
    (c : qbar) (X : Q → P → qbar) :
    (∑ q : Q, ∑ p : P, c * X q p) = c * ∑ q : Q, ∑ p : P, X q p := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.mul_sum]

/-- The exact MA6 degree-one readout:
`h₁(u) = n(n-1) A_r (1+u)^(n-2)`. -/
theorem h1_ordered_formula {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ)
    (r n : ℕ) (hn : 2 ≤ n) (u : qbar) :
    splitDot (orderedPairWeight n F) 1
        (rootAWithPad qval r u) (rootB pval r) =
      (n : qbar) * ((n - 1 : ℕ) : qbar) *
        (∑ q : Q, ∑ p : P,
          (F q p : qbar) * (rootLeg (qval q) r * rootLeg (pval p) r)) *
        (1 + u) ^ (n - 2) := by
  classical
  rw [splitDot_orderedPairWeight_ma4]
  calc
    (∑ q : Q, ∑ p : P, ∑ k : Fin n, ∑ l : Fin n,
        if k ≠ l then
          (F q p : qbar) * splitPower n 1 (rootAWithPad qval r u)
            (rootB pval r) (orderedTuple n q p k l)
        else 0)
        = ∑ q : Q, ∑ p : P, ∑ k : Fin n, ∑ l : Fin n,
            if k ≠ l then
              ((F q p : qbar) *
                (rootLeg (qval q) r * rootLeg (pval p) r)) *
                (1 + u) ^ (n - 2)
            else 0 := by
          apply Finset.sum_congr rfl
          intro q _
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          by_cases hkl : k ≠ l
          · rw [ite_eq_left hkl, ite_eq_left hkl,
              splitPower_pad_perturbation r n hn q q p p k l hkl u]
            ring
          · simp [hkl]
    _ = ∑ q : Q, ∑ p : P,
          (n : qbar) * ((n - 1 : ℕ) : qbar) *
            ((F q p : qbar) *
              (rootLeg (qval q) r * rootLeg (pval p) r)) *
            (1 + u) ^ (n - 2) := by
          apply Finset.sum_congr rfl
          intro q _
          apply Finset.sum_congr rfl
          intro p _
          rw [show (∑ k : Fin n, ∑ l : Fin n,
              if k ≠ l then
                ((F q p : qbar) *
                  (rootLeg (qval q) r * rootLeg (pval p) r)) *
                  (1 + u) ^ (n - 2)
              else 0) =
            (n : qbar) * ((n - 1 : ℕ) : qbar) *
              (((F q p : qbar) *
                (rootLeg (qval q) r * rootLeg (pval p) r)) *
                (1 + u) ^ (n - 2)) by
              exact sum_fin_ne n _]
          ring
    _ = (n : qbar) * ((n - 1 : ℕ) : qbar) *
          (∑ q : Q, ∑ p : P,
            (F q p : qbar) * (rootLeg (qval q) r * rootLeg (pval p) r)) *
          (1 + u) ^ (n - 2) := by
          have hterm (q : Q) (p : P) :
              (n : qbar) * ((n - 1 : ℕ) : qbar) *
                ((F q p : qbar) *
                  (rootLeg (qval q) r * rootLeg (pval p) r)) *
                (1 + u) ^ (n - 2) =
              ((n : qbar) * ((n - 1 : ℕ) : qbar) * (1 + u) ^ (n - 2)) *
                ((F q p : qbar) *
                  (rootLeg (qval q) r * rootLeg (pval p) r)) := by ring
          simp_rw [hterm]
          rw [sum_qp_const_mul]
          ring

/-- The `C_r` sum `Σ_q (q^(1/r)-1) Σ_p M_qp`. -/
def rootPairC {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (F : Q → P → ℤ) (r : ℕ) : qbar :=
  ∑ q : Q, rootLeg (qval q) r * ∑ p : P, (F q p : qbar)

/-- The `A_r` ordered-pair sum `Σ_{q,p} M_qp (q^(1/r)-1)(p^(1/r)-1)`. -/
def rootPairA {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ) (r : ℕ) : qbar :=
  ∑ q : Q, ∑ p : P,
    (F q p : qbar) * (rootLeg (qval q) r * rootLeg (pval p) r)

/-- Coefficients of the full MA6 perturbation family. -/
theorem splitDot_full_family {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ)
    (r n j : ℕ) (hn : 2 ≤ n) (t : qbar) :
    splitDot (orderedPairWeight n F) j
        (rootAMinusE qval r) (rootBPlusTE pval r t) =
      if j = n - 2 then
        (n : qbar) * ((n - 1 : ℕ) : qbar) * t ^ (n - 2) *
          rootPairC qval F r
      else if j = n - 1 then
        (n : qbar) * ((n - 1 : ℕ) : qbar) * t ^ (n - 2) *
          rootPairA qval pval F r
      else 0 := by
  classical
  rw [splitDot_orderedPairWeight_ma4]
  by_cases hj2 : j = n - 2
  · subst j
    rw [ite_eq_left rfl]
    calc
      (∑ q : Q, ∑ p : P, ∑ k : Fin n, ∑ l : Fin n,
          if k ≠ l then
            (F q p : qbar) * splitPower n (n - 2)
              (rootAMinusE qval r) (rootBPlusTE pval r t)
              (orderedTuple n q p k l)
          else 0)
          = ∑ q : Q, ∑ p : P, ∑ k : Fin n, ∑ l : Fin n,
              if k ≠ l then
                ((F q p : qbar) * (rootLeg (qval q) r * t ^ (n - 2)))
              else 0 := by
            apply Finset.sum_congr rfl
            intro q _
            apply Finset.sum_congr rfl
            intro p _
            apply Finset.sum_congr rfl
            intro k _
            apply Finset.sum_congr rfl
            intro l _
            by_cases hkl : k ≠ l
            · rw [ite_eq_left hkl, ite_eq_left hkl,
                splitPower_full_family r n (n - 2) hn q p k l hkl t]
              simp
            · simp [hkl]
      _ = (n : qbar) * ((n - 1 : ℕ) : qbar) * t ^ (n - 2) *
            rootPairC qval F r := by
            have hsum (q : Q) (p : P) :
                (∑ k : Fin n, ∑ l : Fin n,
                  if k ≠ l then
                    ((F q p : qbar) * (rootLeg (qval q) r * t ^ (n - 2)))
                  else 0) =
                (n : qbar) * ((n - 1 : ℕ) : qbar) *
                  ((F q p : qbar) * (rootLeg (qval q) r * t ^ (n - 2))) := by
              exact sum_fin_ne n _
            simp_rw [hsum]
            have hterm (q : Q) (p : P) :
                (n : qbar) * ((n - 1 : ℕ) : qbar) *
                  ((F q p : qbar) * (rootLeg (qval q) r * t ^ (n - 2))) =
                ((n : qbar) * ((n - 1 : ℕ) : qbar) * t ^ (n - 2)) *
                  ((F q p : qbar) * rootLeg (qval q) r) := by ring
            simp_rw [hterm]
            rw [sum_qp_const_mul]
            have hinner (q : Q) :
                (∑ p : P, (F q p : qbar) * rootLeg (qval q) r) =
                  rootLeg (qval q) r * ∑ p : P, (F q p : qbar) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro p _
              ring
            simp_rw [hinner]
            unfold rootPairC
            ring
  · by_cases hj1 : j = n - 1
    · subst j
      have hne : ¬ (n - 1 = n - 2) := by omega
      rw [ite_eq_right hne, ite_eq_left rfl]
      calc
        (∑ q : Q, ∑ p : P, ∑ k : Fin n, ∑ l : Fin n,
            if k ≠ l then
              (F q p : qbar) * splitPower n (n - 1)
                (rootAMinusE qval r) (rootBPlusTE pval r t)
                (orderedTuple n q p k l)
            else 0)
            = ∑ q : Q, ∑ p : P, ∑ k : Fin n, ∑ l : Fin n,
                if k ≠ l then
                  ((F q p : qbar) *
                    (rootLeg (qval q) r * rootLeg (pval p) r * t ^ (n - 2)))
                else 0 := by
              apply Finset.sum_congr rfl
              intro q _
              apply Finset.sum_congr rfl
              intro p _
              apply Finset.sum_congr rfl
              intro k _
              apply Finset.sum_congr rfl
              intro l _
              by_cases hkl : k ≠ l
              · rw [ite_eq_left hkl, ite_eq_left hkl,
                  splitPower_full_family r n (n - 1) hn q p k l hkl t]
                have hne : (n - 1) ≠ n - 2 := by omega
                simp [hne]
              · simp [hkl]
        _ = (n : qbar) * ((n - 1 : ℕ) : qbar) * t ^ (n - 2) *
              rootPairA qval pval F r := by
              have hsum (q : Q) (p : P) :
                  (∑ k : Fin n, ∑ l : Fin n,
                    if k ≠ l then
                      ((F q p : qbar) *
                        (rootLeg (qval q) r * rootLeg (pval p) r * t ^ (n - 2)))
                    else 0) =
                  (n : qbar) * ((n - 1 : ℕ) : qbar) *
                    ((F q p : qbar) *
                      (rootLeg (qval q) r * rootLeg (pval p) r * t ^ (n - 2))) := by
                exact sum_fin_ne n _
              simp_rw [hsum]
              have hterm (q : Q) (p : P) :
                  (n : qbar) * ((n - 1 : ℕ) : qbar) *
                    ((F q p : qbar) *
                      (rootLeg (qval q) r * rootLeg (pval p) r * t ^ (n - 2))) =
                  ((n : qbar) * ((n - 1 : ℕ) : qbar) * t ^ (n - 2)) *
                    ((F q p : qbar) *
                      (rootLeg (qval q) r * rootLeg (pval p) r)) := by ring
              simp_rw [hterm]
              rw [sum_qp_const_mul]
              unfold rootPairA
              ring
    · have hnot2 : ¬ (j = n - 2) := hj2
      have hnot1 : ¬ (j = n - 1) := hj1
      simp only [ite_eq_right hj2, ite_eq_right hj1]
      apply Finset.sum_eq_zero
      intro q _
      apply Finset.sum_eq_zero
      intro p _
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro l _
      by_cases hkl : k ≠ l
      · rw [ite_eq_left hkl, splitPower_full_family r n j hn q p k l hkl t]
        simp [hnot2, hnot1]
      · simp [hkl]

/-- Guaranteed vanishing range of the full perturbation family: all
coefficients below `n - 2` vanish. -/
theorem splitDot_full_family_eq_zero_of_lt {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ)
    (r n j : ℕ) (hn : 2 ≤ n) (hj : j < n - 2) (t : qbar) :
    splitDot (orderedPairWeight n F) j
        (rootAMinusE qval r) (rootBPlusTE pval r t) = 0 := by
  have h1 : j ≠ n - 2 := by omega
  have h2 : j ≠ n - 1 := by omega
  rw [splitDot_full_family qval pval F r n j hn t]
  rw [ite_eq_right h1, ite_eq_right h2]

/-- Coefficient at order `n - 2`: `n(n-1) t^(n-2) C_r`. -/
theorem splitDot_full_family_nminus2 {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ)
    (r n : ℕ) (hn : 2 ≤ n) (t : qbar) :
    splitDot (orderedPairWeight n F) (n - 2)
        (rootAMinusE qval r) (rootBPlusTE pval r t) =
      (n : qbar) * ((n - 1 : ℕ) : qbar) * t ^ (n - 2) *
        rootPairC qval F r := by
  rw [splitDot_full_family qval pval F r n (n - 2) hn t]
  rw [ite_eq_left rfl]

/-- Coefficient at order `n - 1`: `n(n-1) t^(n-2) A_r`. -/
theorem splitDot_full_family_nminus1 {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ)
    (r n : ℕ) (hn : 2 ≤ n) (t : qbar) :
    splitDot (orderedPairWeight n F) (n - 1)
        (rootAMinusE qval r) (rootBPlusTE pval r t) =
      (n : qbar) * ((n - 1 : ℕ) : qbar) * t ^ (n - 2) *
        rootPairA qval pval F r := by
  have hne : (n - 1) ≠ n - 2 := by omega
  rw [splitDot_full_family qval pval F r n (n - 1) hn t]
  rw [ite_eq_right hne, ite_eq_left rfl]

/-! ## The padding budget no-go and λ-scaling identities — MA6 §3–§4 -/

/-- Exact identity behind the MA6 §3 exponent estimate. -/
lemma padding_arch_exponent_identity {D F H P Δ : ℝ} :
    D + F + 4 + H - Δ * P - (D + F + 4 + (3 / 4) * H) =
      (H - P) / 4 + P * (1 / 4 - Δ) := by ring

/-- Since `e(1)=1` forces `P ≤ H`, the per-degree Archimedean exponent stays
strictly positive for `0 ≤ Δ ≤ 1/4`. -/
lemma padding_arch_exponent_pos {D F H P Δ : ℝ}
    (hD : 0 ≤ D) (hF : 0 ≤ F) (hH : 0 ≤ H) (hPnonneg : 0 ≤ P)
    (hPleH : P ≤ H) (hΔ : Δ ≤ 1 / 4) :
    0 < D + F + 4 + H - Δ * P := by
  have hdiff : 0 ≤ (H - P) / 4 + P * (1 / 4 - Δ) := by
    apply add_nonneg
    · exact div_nonneg (sub_nonneg.mpr hPleH) (by norm_num)
    · exact mul_nonneg hPnonneg (sub_nonneg.mpr hΔ)
  have hid := padding_arch_exponent_identity (D := D) (F := F) (H := H) (P := P) (Δ := Δ)
  have hbase : 0 < D + F + 4 + (3 / 4) * H := by nlinarith
  linarith

/-- Exact λ-scaled normalization exponent identity from MA6 §4. -/
lemma padding_lambda_normalized_identity (n D F H P Δ : ℝ) :
    n * (D + F + 4 + H - Δ * P) - (n - 2) * (H - P) =
      n * (D + F + 4) + 2 * H + (n - 2 - n * Δ) * P := by ring

/-- For `n ≥ 5` and `Δ < 1/4`, the λ-normalized coefficient of `P` is
strictly positive, so shrinking `|λ|` worsens the bound. -/
lemma padding_lambda_coeff_pos {n Δ : ℝ} (hn : 5 ≤ n) (hΔ : Δ < 1 / 4) :
    0 < n - 2 - n * Δ := by
  have hnpos : 0 < n := by linarith
  have hlt : n * Δ < n * (1 / 4) := mul_lt_mul_of_pos_left hΔ hnpos
  have hbase : n - 2 - n * (1 / 4) = (3 * n - 8) / 4 := by ring
  have hpos : 0 < (3 * n - 8) / 4 := by nlinarith
  linarith

/-- Joint scaling of the padding by `λ` contributes `λ^(n-2)` to `h₁`. -/
lemma padding_scale_power (lam u : qbar) (n : ℕ) :
    lam ^ (n - 2) * (1 + u) ^ (n - 2) =
      (lam * (1 + u)) ^ (n - 2) := by
  rw [mul_pow]

end

end B1B1Port.MA6
