import Mathlib
import atg_type_ii
import ma10_bridge

/-!
# MA2 §3: exact prime-power decomposition `A_χ(r)`, `B_χ(s)`

This file formalizes the exact decomposition of `ATG.md` MA2 §3:

* `Aχ(r) = Σ_{m,n>U, mn<X, n=r} a_m·χ(mr)`;
* `Bχ(s) = if X < s < N then χ(s) else 0`;
* exact recovery of the original character sums
  `D_χ = Σ_r Λ(r)·A_χ(r)`, `P_χ = Σ_s Λ(s)·B_χ(s)`;
* the product identity
  `D_χ·conj(P_χ) = Σ_{r,s} Λ(r)·Λ(s)·A_χ(r)·conj(B_χ(s))`;
* algebraic integrality of `A_χ(r)`, `B_χ(s)`, and `conj(B_χ(s))`,
  because `truncatedMoebius U m` is integral and character values are zero or roots
  of unity, while the logarithmic weights stay outside the integral coordinates.

No positivity, TP-cheapness, house bound, or Type-II estimate is claimed.
-/

namespace B1B1Port.MA2

open scoped BigOperators
open B1B1Port.ATGTypeII B1B1Port.MA10

noncomputable section

/-! ## The prime-power components -/

/-- The unweighted Type-II component
`A_χ(r) = Σ_{m,n>U, 2mn<N, n=r} a_m·χ(mr)` (MA2 §3). -/
noncomputable def Achi (U N : ℕ) (χ : DirichletCharacter ℂ N) (r : ℕ) : ℂ :=
  ∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r),
    (truncatedMoebius U p.1 : ℂ) * χ ((p.1 * p.2 : ℕ) : ZMod N)

/-- The reflected-prime component
`B_χ(s) = if N/2 < s < N then χ(s) else 0` (MA2 §3). -/
noncomputable def Bchi (N : ℕ) (χ : DirichletCharacter ℂ N) (s : ℕ) : ℂ :=
  if s ∈ reflectedRange N then χ (s : ZMod N) else 0

/-- `B_χ(s)` written directly with the interval condition `N/2 < s < N`. -/
lemma Bchi_eq_ite (N : ℕ) (χ : DirichletCharacter ℂ N) (s : ℕ) :
    Bchi N χ s = if N / 2 < s ∧ s < N then χ (s : ZMod N) else 0 := by
  unfold Bchi
  by_cases h : s ∈ reflectedRange N
  · have h' : N / 2 < s ∧ s < N := mem_reflectedRange_iff.mp h
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ (N / 2 < s ∧ s < N) := fun hh => h (mem_reflectedRange_iff.mpr hh)
    rw [ite_eq_right h, ite_eq_right h']

/-! ## Exact recovery of `D_χ` and `P_χ` -/

/-- `D_χ = Σ_r Λ(r)·A_χ(r)` (MA2 §3). -/
theorem Dchi_eq_sum_Achi (U N : ℕ) (χ : DirichletCharacter ℂ N) :
    Dchi U N χ =
      ∑ r ∈ Finset.range (N + 1),
        (ArithmeticFunction.vonMangoldt r : ℂ) * Achi U N χ r := by
  unfold Dchi Achi
  have hmaps : ∀ p ∈ typeIIPairs U N, p.2 ∈ Finset.range (N + 1) := by
    intro p hp
    unfold typeIIPairs at hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact hp.1.2
  let f : ℕ × ℕ → ℂ := fun p =>
    (truncatedMoebius U p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) *
      χ ((p.1 * p.2 : ℕ) : ZMod N)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := typeIIPairs U N)
    (t := Finset.range (N + 1)) (g := fun p : ℕ × ℕ => p.2) hmaps (f := f)
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp2 : p.2 = r := (Finset.mem_filter.mp hp).2
  simp only [f, hp2]
  ring

/-- `P_χ = Σ_s Λ(s)·B_χ(s)` (MA2 §3). -/
theorem Pchi_eq_sum_Bchi (N : ℕ) (χ : DirichletCharacter ℂ N) :
    Pchi N χ =
      ∑ s ∈ Finset.range (N + 1),
        (ArithmeticFunction.vonMangoldt s : ℂ) * Bchi N χ s := by
  have hsubset : reflectedRange N ⊆ Finset.range (N + 1) := by
    intro s hs
    have h := mem_reflectedRange_iff.mp hs
    exact Finset.mem_range.mpr (by omega)
  have hfilter : (Finset.range (N + 1)).filter (fun s => s ∈ reflectedRange N) =
      reflectedRange N := by
    ext s
    constructor
    · intro hs
      exact (Finset.mem_filter.mp hs).2
    · intro hs
      exact Finset.mem_filter.mpr ⟨hsubset hs, hs⟩
  unfold Pchi Bchi
  calc
    (∑ s ∈ reflectedRange N, (ArithmeticFunction.vonMangoldt s : ℂ) * χ (s : ZMod N))
        = ∑ s ∈ (Finset.range (N + 1)).filter (fun s => s ∈ reflectedRange N),
            (ArithmeticFunction.vonMangoldt s : ℂ) * χ (s : ZMod N) := by
            rw [hfilter]
    _ = ∑ s ∈ Finset.range (N + 1),
          if s ∈ reflectedRange N then
            (ArithmeticFunction.vonMangoldt s : ℂ) * χ (s : ZMod N)
          else 0 := by
            rw [Finset.sum_filter]
    _ = ∑ s ∈ Finset.range (N + 1),
          (ArithmeticFunction.vonMangoldt s : ℂ) *
            (if s ∈ reflectedRange N then χ (s : ZMod N) else 0) := by
            apply Finset.sum_congr rfl
            intro s _
            by_cases hs : s ∈ reflectedRange N <;> simp [hs]

/-- Product form `D_χ·conj(P_χ) = Σ_{r,s} Λ(r)Λ(s)·A_χ(r)·conj(B_χ(s))` (MA2 §3). -/
theorem Dchi_mul_conj_Pchi_eq_sum (U N : ℕ) (χ : DirichletCharacter ℂ N) :
    Dchi U N χ * star (Pchi N χ) =
      ∑ r ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1),
        (ArithmeticFunction.vonMangoldt r : ℂ) *
          (ArithmeticFunction.vonMangoldt s : ℂ) *
          (Achi U N χ r * star (Bchi N χ s)) := by
  have hstar_real : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by simp
  have hconj : star (Pchi N χ) =
      ∑ s ∈ Finset.range (N + 1),
        (ArithmeticFunction.vonMangoldt s : ℂ) * star (Bchi N χ s) := by
    rw [Pchi_eq_sum_Bchi, star_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [star_mul', hstar_real]
  rw [Dchi_eq_sum_Achi, hconj, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Componentwise vanishing of `A_χ` forces `D_χ = 0` (the linear observation consequence
of MA2 §3). -/
theorem Dchi_eq_zero_of_Achi_zero (U N : ℕ) (χ : DirichletCharacter ℂ N)
    (h : ∀ r : ℕ, Achi U N χ r = 0) : Dchi U N χ = 0 := by
  rw [Dchi_eq_sum_Achi]
  apply Finset.sum_eq_zero
  intro r _
  simp [h r]

/-- Componentwise vanishing of `B_χ` forces `P_χ = 0`. -/
theorem Pchi_eq_zero_of_Bchi_zero (N : ℕ) (χ : DirichletCharacter ℂ N)
    (h : ∀ s : ℕ, Bchi N χ s = 0) : Pchi N χ = 0 := by
  rw [Pchi_eq_sum_Bchi]
  apply Finset.sum_eq_zero
  intro s _
  simp [h s]

/-! ## Algebraic integrality of the components -/

/-- `truncatedMoebius U m` is an integer cast. -/
lemma truncatedMoebius_exists_intCast (U m : ℕ) :
    ∃ z : ℤ, truncatedMoebius U m = (z : ℝ) := by
  refine ⟨∑ d ∈ m.divisors.filter (fun d => U < d), ArithmeticFunction.moebius d, ?_⟩
  unfold truncatedMoebius
  push_cast
  rfl

lemma truncatedMoebius_complex_exists_intCast (U m : ℕ) :
    ∃ z : ℤ, (truncatedMoebius U m : ℂ) = (z : ℂ) := by
  obtain ⟨z, hz⟩ := truncatedMoebius_exists_intCast U m
  refine ⟨z, ?_⟩
  rw [hz]
  norm_cast

/-- Every value of a Dirichlet character is an algebraic integer in `ℂ`:
it is either `0` (nonunit argument) or a root of unity (unit argument). -/
lemma isIntegral_char_apply (N : ℕ) [Fact (1 < N)]
    (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    IsIntegral ℤ (χ a) := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hcard_pos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
    have hpow : (χ (u : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← map_pow]
      have hu : ((u : ZMod N) ^ Fintype.card (ZMod N)ˣ : ZMod N) = 1 := by
        rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
      rw [hu]
      exact χ.map_one
    exact IsIntegral.of_pow hcard_pos (by rw [hpow]; exact isIntegral_one)
  · rw [MulChar.map_nonunit χ ha]
    exact isIntegral_zero

/-- Complex conjugate of a character value is also an algebraic integer. -/
lemma isIntegral_star_char_apply (N : ℕ) [Fact (1 < N)]
    (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    IsIntegral ℤ (star (χ a)) := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hcard_pos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
    have hpow : (star (χ (u : ZMod N))) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← star_pow]
      have hpow' : (χ (u : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1 := by
        rw [← map_pow]
        have hu : ((u : ZMod N) ^ Fintype.card (ZMod N)ˣ : ZMod N) = 1 := by
          rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
        rw [hu]
        exact χ.map_one
      rw [hpow', star_one]
    exact IsIntegral.of_pow hcard_pos (by rw [hpow]; exact isIntegral_one)
  · rw [MulChar.map_nonunit χ ha, star_zero]
    exact isIntegral_zero

/-- Every `A_χ(r)` is an algebraic integer (MA2 §3). -/
theorem Achi_isIntegral (U N : ℕ) [Fact (1 < N)]
    (χ : DirichletCharacter ℂ N) (r : ℕ) :
    IsIntegral ℤ (Achi U N χ r) := by
  unfold Achi
  apply IsIntegral.sum
  intro p _
  obtain ⟨z, hz⟩ := truncatedMoebius_complex_exists_intCast U p.1
  rw [hz]
  exact (isIntegral_intCast z).mul (isIntegral_char_apply N χ ((p.1 * p.2 : ℕ) : ZMod N))

/-- Every `B_χ(s)` is an algebraic integer (MA2 §3). -/
theorem Bchi_isIntegral (N : ℕ) [Fact (1 < N)]
    (χ : DirichletCharacter ℂ N) (s : ℕ) :
    IsIntegral ℤ (Bchi N χ s) := by
  unfold Bchi
  split_ifs with hs
  · exact isIntegral_char_apply N χ (s : ZMod N)
  · exact isIntegral_zero

/-- The complex conjugate `conj(B_χ(s))` is an algebraic integer (MA2 §3). -/
theorem star_Bchi_isIntegral (N : ℕ) [Fact (1 < N)]
    (χ : DirichletCharacter ℂ N) (s : ℕ) :
    IsIntegral ℤ (star (Bchi N χ s)) := by
  unfold Bchi
  split_ifs with hs
  · exact isIntegral_star_char_apply N χ (s : ZMod N)
  · rw [star_zero]
    exact isIntegral_zero

end

end B1B1Port.MA2
