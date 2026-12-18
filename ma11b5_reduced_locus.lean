import Mathlib
import ma11b2_b4

/-!
# MA11-B5: an explicit normalized single-pair assembler

The grid obstruction does not apply to a reduced locus consisting of one prescribed
pair.  On a format with a normalized unit coordinate `u`, an integer polynomial `q`
which annihilates `a k` but not the integer target `Y k` gives an explicit integral
probe.  At copy number `(q ^ R).natDegree`, its form is the homogenization of
`q ^ R` in the coordinates `(u, k)`.  Consequently it is nonzero at `Y` and its split
coefficients vanish below order `R` at `(a, b)`, for every direction `b` normalized by
`b u = 0`.

This is a genuine finite/reduced-locus construction, not an instance of the original
all-cheap-atoms assembler.  It has a fixed exponential height rate for each fixed `q`,
but does not prescribe the Goldbach bridge probe, prove `TP`-cheapness, or supply height
and proximity estimates uniform over varying atoms.
-/

namespace B1B1Port.MA11B5

open Polynomial Finset
open scoped BigOperators
open B1B1Port.MA4 B1B1Port.MA11B

noncomputable section

/-- The word whose first `m` positions are `k` and whose remaining positions are the
normalized unit coordinate `u`. -/
def prefixWord {I : Type} (u k : I) {n : ℕ} (m : ℕ) : Fin n → I :=
  fun t => if (t : ℕ) < m then k else u

/-- The homogeneous probe associated to `p : ℤ[X]`: the coefficient of `X^m` is put on
the single word with `m` copies of `k` and `p.natDegree - m` copies of `u`. -/
def polynomialProbe {I : Type} (u k : I) (p : ℤ[X]) : (Fin p.natDegree → I) → ℤ := by
  classical
  exact fun i => ∑ m ∈ range (p.natDegree + 1),
    if i = prefixWord u k m then p.coeff m else 0

/-- Expanding a polynomial probe reduces the split pairing to its `p.natDegree + 1`
prefix words. -/
lemma splitDot_polynomialProbe {I R : Type} [Fintype I] [CommRing R]
    (u k : I) (p : ℤ[X]) (j : ℕ) (a b : I → R) :
    splitDot (polynomialProbe u k p) j a b =
      ∑ m ∈ range (p.natDegree + 1), (p.coeff m : R) *
        splitPower p.natDegree j a b (prefixWord u k m) := by
  classical
  unfold splitDot polynomialProbe
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_eq_single (prefixWord u k m)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- On a normalized unit coordinate, the split power on a prefix word is the split power
of the selected affine line, raised to the prefix length. -/
lemma splitPower_prefixWord {I R : Type} [Fintype I] [CommRing R]
    {u k : I} {n m j : ℕ} (hm : m ≤ n) (a b : I → R)
    (hau : a u = 1) (hbu : b u = 0) :
    splitPower n j a b (prefixWord u k m) =
      ((C (a k) + X * C (b k)) ^ m).coeff j := by
  classical
  unfold splitPower
  have hfac : ∀ t : Fin n,
      C (a (prefixWord u k m t)) + X * C (b (prefixWord u k m t)) =
        if (t : ℕ) < m then C (a k) + X * C (b k) else 1 := by
    intro t
    by_cases ht : (t : ℕ) < m <;> simp [prefixWord, ht, hau, hbu]
  rw [Finset.prod_congr rfl (fun t _ => hfac t), Finset.prod_ite]
  simp [Fin.card_filter_val_lt, Nat.min_eq_right hm]

/-- **Exact polynomial-probe identity.** The degree-`j` split coefficient is the
corresponding coefficient of `p` evaluated along the selected affine line. -/
theorem splitDot_polynomialProbe_eq_coeff {I R : Type} [Fintype I] [CommRing R]
    {u k : I} (p : ℤ[X]) (j : ℕ) (a b : I → R)
    (hau : a u = 1) (hbu : b u = 0) :
    splitDot (polynomialProbe u k p) j a b =
      (p.eval₂ (Int.castRingHom R[X]) (C (a k) + X * C (b k))).coeff j := by
  classical
  rw [splitDot_polynomialProbe]
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _)]
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro m hm
  rw [splitPower_prefixWord (Nat.lt_succ_iff.mp (mem_range.mp hm)) a b hau hbu]
  simp

/-- If `q` annihilates `a k`, then every split coefficient of the probe for `q ^ R`
below order `R` vanishes.  The direction `b` is arbitrary apart from its normalized unit
coordinate. -/
theorem polynomialProbe_pow_coeff_eq_zero {I R : Type} [Fintype I] [CommRing R]
    {u k : I} (q : ℤ[X]) (r j : ℕ) (a b : I → R)
    (hau : a u = 1) (hbu : b u = 0)
    (hq : Polynomial.aeval (a k) q = 0) (hj : j < r) :
    splitDot (polynomialProbe u k (q ^ r)) j a b = 0 := by
  let z : R[X] := C (a k) + X * C (b k)
  let qz : R[X] := q.eval₂ (Int.castRingHom R[X]) z
  have hqz0 : qz.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (Polynomial.evalRingHom (0 : R)) qz = 0
    rw [Polynomial.hom_eval₂ q (Int.castRingHom R[X]) (Polynomial.evalRingHom (0 : R)) z]
    have hcomp : (Polynomial.evalRingHom (0 : R)).comp (Int.castRingHom R[X]) =
        Int.castRingHom R := by
      ext x
      simp
    rw [hcomp]
    simpa [z, Polynomial.aeval_def] using hq
  have hXdvd : X ∣ qz := Polynomial.X_dvd_iff.mpr hqz0
  have hpowdvd : X ^ r ∣ qz ^ r := pow_dvd_pow_of_dvd hXdvd r
  rw [splitDot_polynomialProbe_eq_coeff (q ^ r) j a b hau hbu]
  change ((q ^ r).eval₂ (Int.castRingHom R[X]) z).coeff j = 0
  rw [Polynomial.eval₂_pow]
  exact Polynomial.X_pow_dvd_iff.mp hpowdvd j hj

/-- The target value of the probe for `p` is the integer value `p(Y k)`. -/
theorem polynomialProbe_target {I : Type} [Fintype I]
    {u k : I} (p : ℤ[X]) (Y : I → ℤ) (hYu : Y u = 1) :
    splitDot (polynomialProbe u k p) 0 (fun i => (Y i : ℂ)) 0 =
      (Polynomial.aeval (Y k) p : ℂ) := by
  rw [splitDot_polynomialProbe_eq_coeff p 0 _ 0]
  · simp
  · simp [hYu]
  · simp

/-! ## A fixed exponential coefficient-height rate -/

/-- Polynomial whose coefficients are the real absolute values of those of `p`. -/
def absPoly (p : ℤ[X]) : ℝ[X] :=
  p.sum fun n c => C |(c : ℝ)| * X ^ n

/-- The `ℓ¹` mass of the coefficients of an integer polynomial. -/
def coeffMass (p : ℤ[X]) : ℝ := (absPoly p).eval 1

lemma coeff_absPoly (p : ℤ[X]) (m : ℕ) :
    (absPoly p).coeff m = |(p.coeff m : ℝ)| := by
  classical
  simp only [absPoly, Polynomial.sum_def, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b hb hbm
      simp [Ne.symm hbm]
    · simp [hm]
  · rw [Finset.sum_eq_zero]
    · simp only [Polynomial.mem_support_iff, not_not] at hm
      simp [hm]
    · intro b hb
      have hbm : b ≠ m := fun h => hm (h ▸ hb)
      simp [Ne.symm hbm]

lemma natDegree_absPoly_le (p : ℤ[X]) :
    (absPoly p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_absPoly, p.coeff_eq_zero_of_natDegree_lt hn]
  simp

lemma coeffMass_eq_sum (p : ℤ[X]) :
    coeffMass p = ∑ m ∈ range (p.natDegree + 1), |(p.coeff m : ℝ)| := by
  rw [coeffMass, Polynomial.eval_eq_sum_range'
    (lt_of_le_of_lt (natDegree_absPoly_le p) (Nat.lt_succ_self _)) 1]
  apply Finset.sum_congr rfl
  intro m hm
  rw [coeff_absPoly]
  simp

lemma coeffMass_nonneg (p : ℤ[X]) : 0 ≤ coeffMass p := by
  rw [coeffMass_eq_sum]
  positivity

lemma coeff_le_absPoly_mul (p q : ℤ[X]) (m : ℕ) :
    |((p * q).coeff m : ℝ)| ≤ ((absPoly p) * (absPoly q)).coeff m := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  push_cast
  simp_rw [coeff_absPoly]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro x hx
  rw [abs_mul]

lemma absPoly_one : absPoly (1 : ℤ[X]) = 1 := by
  change (1 : ℤ[X]).sum (fun n c => C |(c : ℝ)| * X ^ n) = 1
  rw [show (1 : ℤ[X]) = C 1 by rfl, Polynomial.sum_C_index (by simp)]
  simp

/-- Coefficient mass is submultiplicative. -/
lemma coeffMass_mul_le (p q : ℤ[X]) :
    coeffMass (p * q) ≤ coeffMass p * coeffMass q := by
  let N := (p * q).natDegree + (absPoly p * absPoly q).natDegree + 1
  have hpq : (p * q).natDegree < N := by simp [N]
  have habs : (absPoly p * absPoly q).natDegree < N := by simp [N]
  simp only [coeffMass]
  rw [← Polynomial.eval_mul]
  rw [Polynomial.eval_eq_sum_range' habs 1]
  have hmass : (absPoly (p * q)).eval 1 =
      ∑ m ∈ range N, |((p * q).coeff m : ℝ)| := by
    change Polynomial.eval₂ (RingHom.id ℝ) 1
      ((p * q).sum fun n c => C |(c : ℝ)| * X ^ n) = _
    rw [Polynomial.eval₂_sum]
    rw [Polynomial.sum_over_range' (p * q) (fun n => by simp) N hpq]
    apply Finset.sum_congr rfl
    intro m hm
    simp
  rw [hmass]
  simp only [one_pow, mul_one]
  exact Finset.sum_le_sum fun m _ => coeff_le_absPoly_mul p q m

lemma coeffMass_pow_le (q : ℤ[X]) (r : ℕ) :
    coeffMass (q ^ r) ≤ coeffMass q ^ r := by
  induction r with
  | zero => simp [coeffMass, absPoly_one]
  | succ r ih =>
      calc
        coeffMass (q ^ (r + 1)) = coeffMass (q ^ r * q) := by rw [pow_succ]
        _ ≤ coeffMass (q ^ r) * coeffMass q := coeffMass_mul_le _ _
        _ ≤ coeffMass q ^ r * coeffMass q :=
          mul_le_mul_of_nonneg_right ih (coeffMass_nonneg q)
        _ = coeffMass q ^ (r + 1) := by rw [pow_succ]

lemma abs_polynomialProbe_le {I : Type} (u k : I) (p : ℤ[X])
    (i : Fin p.natDegree → I) :
    |(polynomialProbe u k p i : ℝ)| ≤ coeffMass p := by
  classical
  rw [coeffMass_eq_sum]
  unfold polynomialProbe
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro m hm
  split_ifs <;> simp

/-- Every coefficient of the power probe is bounded by `coeffMass q ^ r`. -/
lemma polynomialProbe_pow_le {I : Type} (u k : I) (q : ℤ[X]) (r : ℕ)
    (i : Fin (q ^ r).natDegree → I) :
    |(polynomialProbe u k (q ^ r) i : ℝ)| ≤ coeffMass q ^ r :=
  (abs_polynomialProbe_le u k (q ^ r) i).trans (coeffMass_pow_le q r)

lemma one_le_coeffMass (q : ℤ[X]) (hq : q ≠ 0) :
    1 ≤ coeffMass q := by
  rw [coeffMass_eq_sum]
  have hne : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  have habs : (1 : ℝ) ≤ |(q.coeff q.natDegree : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  exact habs.trans (Finset.single_le_sum
    (fun m _ => abs_nonneg (q.coeff m : ℝ))
    (Finset.mem_range.mpr (Nat.lt_succ_self _)))

/-- **Fixed exponential height rate.**  For nonzero nonconstant `q`, the rate
`log(coeffMass q) / deg q` is independent of the power `r`. -/
lemma polynomialProbe_pow_exp_height {I : Type} (u k : I)
    (q : ℤ[X]) (r : ℕ) (hq : q ≠ 0) (hd : 0 < q.natDegree)
    (i : Fin (q ^ r).natDegree → I) :
    |(polynomialProbe u k (q ^ r) i : ℝ)| ≤
      Real.exp ((Real.log (coeffMass q) / q.natDegree) * (q ^ r).natDegree) := by
  have hdR : (0 : ℝ) < q.natDegree := by exact_mod_cast hd
  have hA : 0 < coeffMass q := zero_lt_one.trans_le (one_le_coeffMass q hq)
  refine (polynomialProbe_pow_le u k q r i).trans ?_
  rw [Polynomial.natDegree_pow]
  push_cast
  calc
    coeffMass q ^ r = Real.exp ((r : ℝ) * Real.log (coeffMass q)) := by
      rw [Real.exp_nat_mul, Real.exp_log hA]
    _ = Real.exp (Real.log (coeffMass q) / q.natDegree *
        (r * q.natDegree)) := by
      congr 1
      field_simp
    _ ≤ _ := le_rfl

lemma natDegree_pos_of_separating {S : Type} [CommRing S]
    (q : ℤ[X]) (x y : S)
    (hq : Polynomial.aeval x q = 0) (hqY : Polynomial.aeval y q ≠ 0) :
    0 < q.natDegree := by
  rcases Nat.eq_zero_or_pos q.natDegree with hd | hd
  · have hqC := q.eq_C_of_natDegree_eq_zero hd
    rw [hqC] at hq hqY
    simp only [Polynomial.aeval_C] at hq hqY
    exact (hqY hq).elim
  · exact hd

/-- **Normalized single-pair assembler.**  If an integral polynomial annihilates the
selected base coordinate but not the corresponding target coordinate, then for every
`R` there is an integral probe nonzero at the target and vanishing below order `R` on
the selected pair. -/
theorem exists_singlePair_probe {I : Type} [Fintype I]
    {u k : I} (q : ℤ[X]) (r : ℕ) (Y : I → ℤ) (a b : I → ℂ)
    (hYu : Y u = 1) (hau : a u = 1) (hbu : b u = 0)
    (hq : Polynomial.aeval (a k) q = 0)
    (hqY : Polynomial.aeval (Y k) q ≠ 0) :
    ∃ f : (Fin (q ^ r).natDegree → I) → ℤ,
      splitDot f 0 (fun i => (Y i : ℂ)) 0 ≠ 0 ∧
      ∀ j < r, splitDot f j a b = 0 := by
  refine ⟨polynomialProbe u k (q ^ r), ?_, ?_⟩
  · rw [polynomialProbe_target (q ^ r) Y hYu, map_pow]
    exact_mod_cast pow_ne_zero r hqY
  · intro j hj
    exact polynomialProbe_pow_coeff_eq_zero q r j a b hau hbu hq hj

/-- The normalized single-pair probe simultaneously has target nonvanishing, vanishing
below the prescribed order, and the fixed exponential height rate supplied by `q`. -/
theorem exists_singlePair_probe_with_height {I : Type} [Fintype I]
    {u k : I} (q : ℤ[X]) (r : ℕ) (Y : I → ℤ) (a b : I → ℂ)
    (hYu : Y u = 1) (hau : a u = 1) (hbu : b u = 0)
    (hq : Polynomial.aeval (a k) q = 0)
    (hqY : Polynomial.aeval (Y k) q ≠ 0) :
    ∃ f : (Fin (q ^ r).natDegree → I) → ℤ,
      splitDot f 0 (fun i => (Y i : ℂ)) 0 ≠ 0 ∧
      (∀ j < r, splitDot f j a b = 0) ∧
      ∀ i, |(f i : ℝ)| ≤ Real.exp ((Real.log (coeffMass q) / q.natDegree) *
        (q ^ r).natDegree) := by
  have hq0 : q ≠ 0 := by
    intro hzero
    rw [hzero] at hqY
    simp at hqY
  have hqYC : Polynomial.aeval (Y k : ℂ) q ≠ 0 := by
    intro hzero
    apply hqY
    have hinj : Function.Injective (fun z : ℤ => (z : ℂ)) := Int.cast_injective
    apply hinj
    change (Int.castRingHom ℂ) (Polynomial.aeval (Y k) q) = 0
    rw [Polynomial.map_aeval_eq_aeval_map
      (R := ℤ) (φ := RingHom.id ℤ) (ψ := Int.castRingHom ℂ) (by ext; simp)]
    simpa using hzero
  have hd : 0 < q.natDegree :=
    natDegree_pos_of_separating q (a k) (Y k : ℂ) hq hqYC
  refine ⟨polynomialProbe u k (q ^ r), ?_, ?_, ?_⟩
  · rw [polynomialProbe_target (q ^ r) Y hYu, map_pow]
    exact_mod_cast pow_ne_zero r hqY
  · intro j hj
    exact polynomialProbe_pow_coeff_eq_zero q r j a b hau hbu hq hj
  · intro i
    exact polynomialProbe_pow_exp_height u k q r hq0 hd i

/-- The same construction supplies `PairVanishes` whenever `θ * n < R`. -/
theorem polynomialProbe_pow_pairVanishes {I R : Type} [Fintype I] [CommRing R]
    {u k : I} (q : ℤ[X]) (r : ℕ) (θ : ℝ) (a b : I → R)
    (hau : a u = 1) (hbu : b u = 0)
    (hq : Polynomial.aeval (a k) q = 0)
    (hθ : θ * (q ^ r).natDegree < r) :
    PairVanishes (polynomialProbe u k (q ^ r)) θ a b := by
  intro j hj
  apply polynomialProbe_pow_coeff_eq_zero q r j a b hau hbu hq
  have hlt : (j : ℝ) < (r : ℝ) := lt_of_le_of_lt hj hθ
  exact_mod_cast hlt

/-- A rate condition depending only on `deg q`, not on the power `R`.  Since
`deg (q^R) = R * deg q` over `ℤ`, every fixed `θ < 1 / deg q` works at every positive
power `R`. -/
theorem polynomialProbe_pow_pairVanishes_of_degree {I R : Type} [Fintype I] [CommRing R]
    {u k : I} (q : ℤ[X]) {r : ℕ} (hr : 0 < r) (θ : ℝ) (a b : I → R)
    (hau : a u = 1) (hbu : b u = 0) (hq : Polynomial.aeval (a k) q = 0)
    (hθ : θ * q.natDegree < 1) :
    PairVanishes (polynomialProbe u k (q ^ r)) θ a b := by
  apply polynomialProbe_pow_pairVanishes q r θ a b hau hbu hq
  rw [Polynomial.natDegree_pow]
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  push_cast
  nlinarith [mul_lt_mul_of_pos_right hθ hrR]

/-- The integral minimal polynomial supplies the normalized single-pair vanishing
statement directly over `qbar`. -/
theorem minpoly_pairVanishes {I : Type} [Fintype I]
    {u k : I} (r : ℕ) (θ : ℝ) (a b : I → qbar)
    (hau : a u = 1) (hbu : b u = 0)
    (hθ : θ * ((minpoly ℤ (a k)) ^ r).natDegree < r) :
    PairVanishes (polynomialProbe u k ((minpoly ℤ (a k)) ^ r)) θ a b :=
  polynomialProbe_pow_pairVanishes (minpoly ℤ (a k)) r θ a b hau hbu
    (minpoly.aeval ℤ (a k)) hθ

/-- The integral minimal polynomial separates an algebraic integer from every distinct
rational integer. -/
lemma minpoly_int_aeval_ne_zero {α : qbar} (hα : IsIntegral ℤ α) {y : ℤ}
    (hne : α ≠ (y : qbar)) : Polynomial.aeval y (minpoly ℤ α) ≠ 0 := by
  intro hy
  have hαQ : IsIntegral ℚ α := hα.tower_top
  have hmin : minpoly ℚ α = (minpoly ℤ α).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα
  have hyQ : Polynomial.IsRoot (minpoly ℚ α) (y : ℚ) := by
    change Polynomial.aeval (y : ℚ) (minpoly ℚ α) = 0
    apply (algebraMap ℚ qbar).injective
    rw [Polynomial.map_aeval_eq_aeval_map
      (R := ℚ) (φ := RingHom.id ℚ) (ψ := algebraMap ℚ qbar) (by ext; simp)]
    simp only [Polynomial.map_id, map_zero]
    rw [hmin, Polynomial.aeval_map_algebraMap]
    have hmapZ := Polynomial.map_aeval_eq_aeval_map
      (R := ℤ) (φ := RingHom.id ℤ) (ψ := algebraMap ℤ qbar) (by ext; simp) (minpoly ℤ α) y
    rw [hy, map_zero] at hmapZ
    have hyCast : (algebraMap ℤ qbar) y = (algebraMap ℚ qbar) (y : ℚ) :=
      IsScalarTower.algebraMap_apply ℤ ℚ qbar y
    rw [← hyCast]
    simpa only [Polynomial.map_id, RingHom.id_apply] using hmapZ.symm
  have hroot := minpoly.root hαQ hyQ
  exact hne hroot.symm

/-- **Integral normalized single-pair assembler.**  Integrality and separation in one
coordinate are enough; no annihilating polynomial has to be supplied explicitly. -/
theorem exists_integral_singlePair_probe {I : Type} [Fintype I]
    {u k : I} (r : ℕ) (Y : I → ℤ) (a b : I → qbar)
    (hYu : Y u = 1) (hau : a u = 1) (hbu : b u = 0)
    (hak : IsIntegral ℤ (a k)) (hne : a k ≠ (Y k : qbar)) :
    ∃ f : (Fin ((minpoly ℤ (a k)) ^ r).natDegree → I) → ℤ,
      splitDot f 0 (fun i => (Y i : qbar)) 0 ≠ 0 ∧
      ∀ j < r, splitDot f j a b = 0 := by
  let q := minpoly ℤ (a k)
  have hq : Polynomial.aeval (a k) q = 0 := minpoly.aeval ℤ (a k)
  have hqY : Polynomial.aeval (Y k) q ≠ 0 := minpoly_int_aeval_ne_zero hak hne
  -- The statement over `qbar` follows from the complex construction by injectivity.
  let ac : I → ℂ := fun i => algebraMap qbar ℂ (a i)
  let bc : I → ℂ := fun i => algebraMap qbar ℂ (b i)
  have hauc : ac u = 1 := by simp [ac, hau]
  have hbuc : bc u = 0 := by simp [bc, hbu]
  have hqc : Polynomial.aeval (ac k) q = 0 := by
    have hmap := Polynomial.map_aeval_eq_aeval_map
      (R := ℤ) (φ := algebraMap ℤ qbar) (ψ := algebraMap qbar ℂ) (by ext; simp) q (a k)
    rw [hq, map_zero] at hmap
    rw [Polynomial.aeval_map_algebraMap] at hmap
    simpa [ac] using hmap.symm
  obtain ⟨f, hneC, hvanC⟩ := exists_singlePair_probe q r Y ac bc hYu hauc hbuc hqc hqY
  refine ⟨f, ?_, ?_⟩
  · intro hzero
    apply hneC
    have hmap := map_splitDot (algebraMap qbar ℂ) f 0
      (fun i => (Y i : qbar)) (0 : I → qbar)
    rw [hzero, map_zero] at hmap
    have hz : (0 : I → ℂ) = fun _ => (0 : ℂ) := by ext; simp
    rw [hz]
    simpa only [Pi.zero_apply, map_zero, map_intCast] using hmap.symm
  · intro j hj
    apply (algebraMap qbar ℂ).injective
    rw [map_zero, map_splitDot]
    exact hvanC j hj

/-- A fixed finite probe at positive copy number admits *some* exponential coefficient
height.  This is only an existence statement: the resulting constant depends on the
probe and copy number and gives no uniform assembler bound. -/
lemma exists_coefficient_height {I : Type} [Fintype I] {n : ℕ}
    (hn : 0 < n) (f : (Fin n → I) → ℤ) :
    ∃ F : ℝ, ∀ i, |(f i : ℝ)| ≤ Real.exp (F * n) := by
  let F : ℝ := ∑ i : Fin n → I, |(f i : ℝ)|
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨F, fun i => ?_⟩
  have hi : |(f i : ℝ)| ≤ F := Finset.single_le_sum
    (fun j _ => abs_nonneg (f j : ℝ)) (Finset.mem_univ i)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hFn : F ≤ F * n := by nlinarith
  have hexp : F * n ≤ Real.exp (F * n) := by
    have := Real.add_one_le_exp (F * n)
    linarith
  exact hi.trans (hFn.trans hexp)

/-- The target itself is an unavoidable exceptional base atom.  Order-zero vanishing at
`a = Y` is incompatible with target nonvanishing, regardless of the direction or the
coefficient height. -/
theorem not_pairVanishes_at_target {I : Type} [Fintype I] [DecidableEq I]
    {n : ℕ} (f : (Fin n → I) → ℤ) (θ : ℝ) (Y : I → ℤ) (b : I → ℂ)
    (hθ : 0 ≤ θ) (hne : splitDot f 0 (fun i => (Y i : ℂ)) 0 ≠ 0) :
    ¬ PairVanishes f θ (fun i => (Y i : ℂ)) b := by
  intro hvan
  have h0 := hvan 0 (mul_nonneg hθ (Nat.cast_nonneg n))
  rw [splitDot_zero_eq_form] at h0
  apply hne
  rw [splitDot_zero_eq_form]
  exact h0

/-- The homogeneous form on an affine line, as a polynomial in the line parameter. -/
def lineForm {I R : Type} [Fintype I] [CommRing R] {n : ℕ}
    (f : (Fin n → I) → ℤ) (a b : I → R) : R[X] :=
  form f (fun i => C (a i) + X * C (b i))

lemma lineForm_coeff {I R : Type} [Fintype I] [CommRing R] {n : ℕ}
    (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    (lineForm f a b).coeff j = splitDot f j a b := by
  classical
  unfold lineForm form splitDot splitPower
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  simp

lemma splitPower_eq_zero_of_lt {I R : Type} [CommSemiring R]
    {n j : ℕ} (h : n < j) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i = 0 := by
  classical
  rw [splitPower_sum, Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]

lemma splitDot_eq_zero_of_lt {I R : Type} [Fintype I] [CommRing R]
    {n j : ℕ} (f : (Fin n → I) → ℤ) (h : n < j) (a b : I → R) :
    splitDot f j a b = 0 := by
  classical
  unfold splitDot
  apply Finset.sum_eq_zero
  intro i _
  rw [splitPower_eq_zero_of_lt h, mul_zero]

lemma eval_lineForm_one {I R : Type} [Fintype I] [CommRing R] {n : ℕ}
    (f : (Fin n → I) → ℤ) (a b : I → R) :
    (lineForm f a b).eval 1 = splitDot f 0 (a + b) 0 := by
  classical
  rw [splitDot_zero_eq_form]
  unfold lineForm form
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  simp

/-- **No-go for excessive copy-dependent rates.**  A `far` pair with nonzero target
cannot have `θ ≥ 1`: all coefficients of its line polynomial then vanish, and evaluation
at the endpoint `a + (Y-a) = Y` gives a contradiction. -/
theorem splitDot_target_eq_zero_of_pairVanishes_far_of_one_le {I : Type} [Fintype I]
    {n : ℕ} {θ : ℝ} (f : (Fin n → I) → ℤ) (a : I → ℂ) (Y : I → ℤ)
    (hθ : 1 ≤ θ)
    (hvan : PairVanishes f θ a ((fun i => (Y i : ℂ)) - a)) :
    splitDot f 0 (fun i => (Y i : ℂ)) 0 = 0 := by
  let b : I → ℂ := (fun i => (Y i : ℂ)) - a
  have hcoeff : ∀ j, (lineForm f a b).coeff j = 0 := by
    intro j
    rw [lineForm_coeff]
    by_cases hj : j ≤ n
    · apply hvan j
      have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc
        (j : ℝ) ≤ n := hjn
        _ = 1 * n := by ring
        _ ≤ θ * n := mul_le_mul_of_nonneg_right hθ hn0
    · exact splitDot_eq_zero_of_lt f (Nat.lt_of_not_ge hj) a b
  have hzero : lineForm f a b = 0 :=
    AddMonoidAlgebra.coeff_eq_zero.mp (Finsupp.ext hcoeff)
  have hev := congrArg (Polynomial.eval 1) hzero
  rw [eval_lineForm_one] at hev
  have hab : a + b = (fun i => (Y i : ℂ)) := by
    ext i
    simp [b]
  rw [hab] at hev
  simpa using hev

/-- **Exact normalized single-pair criterion.**  For integral `qbar` atoms with the
usual normalized unit coordinate and any prescribed order `R > 0`, an integral probe
which is nonzero at the target and vanishes below order `R` at the selected pair exists
at some copy number exactly when the base atom differs from the target. -/
theorem exists_probe_below_order_iff_ne_target {I : Type} [Fintype I] [DecidableEq I]
    {u : I} {r : ℕ} (hr : 0 < r) (Y : I → ℤ) (a b : I → qbar)
    (hYu : Y u = 1) (hau : a u = 1) (hbu : b u = 0)
    (haint : IntegralAtom a) :
    (∃ (n : ℕ) (f : (Fin n → I) → ℤ),
      splitDot f 0 (fun i => (Y i : qbar)) 0 ≠ 0 ∧
      ∀ j < r, splitDot f j a b = 0) ↔
    a ≠ (fun i => (Y i : qbar)) := by
  constructor
  · rintro ⟨n, f, hne, hvan⟩ rfl
    apply hne
    have h0 := hvan 0 hr
    rw [splitDot_zero_eq_form] at h0 ⊢
    exact h0
  · intro hne
    have hex : ∃ k, a k ≠ (Y k : qbar) := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hne (funext h)
    obtain ⟨k, hk⟩ := hex
    exact ⟨_, exists_integral_singlePair_probe r Y a b hYu hau hbu (haint k) hk⟩

end

#print axioms B1B1Port.MA11B5.splitDot_polynomialProbe_eq_coeff
#print axioms B1B1Port.MA11B5.polynomialProbe_pow_coeff_eq_zero
#print axioms B1B1Port.MA11B5.polynomialProbe_target
#print axioms B1B1Port.MA11B5.coeffMass_pow_le
#print axioms B1B1Port.MA11B5.polynomialProbe_pow_exp_height
#print axioms B1B1Port.MA11B5.exists_singlePair_probe
#print axioms B1B1Port.MA11B5.exists_singlePair_probe_with_height
#print axioms B1B1Port.MA11B5.polynomialProbe_pow_pairVanishes
#print axioms B1B1Port.MA11B5.polynomialProbe_pow_pairVanishes_of_degree
#print axioms B1B1Port.MA11B5.minpoly_pairVanishes
#print axioms B1B1Port.MA11B5.minpoly_int_aeval_ne_zero
#print axioms B1B1Port.MA11B5.exists_integral_singlePair_probe
#print axioms B1B1Port.MA11B5.exists_coefficient_height
#print axioms B1B1Port.MA11B5.not_pairVanishes_at_target
#print axioms B1B1Port.MA11B5.splitDot_target_eq_zero_of_pairVanishes_far_of_one_le
#print axioms B1B1Port.MA11B5.exists_probe_below_order_iff_ne_target

end B1B1Port.MA11B5
