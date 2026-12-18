import Mathlib
import atg_type_ii
import ma4_root_degree
import ma8_n2_budget
import ma10_bridge

/-!
# MA11.2.10 §1: exact principal-character contribution

For the principal character `χ₀ = 1` on `DirichletCharacter ℂ N`:

* `χ₀(s) = 1` on units `(s, N) = 1` and `0` on nonunits, with `χ₀(-1) = 1`;
* `P_{χ₀} = Σ_{N/2 < s < N, (s,N)=1} Λ(s)`, real and nonnegative;
* `D_{χ₀} = Σ_{m,n>U, 2mn<N, (mn,N)=1} a_m·Λ(n)`, real-valued and signed;
* the contribution of `χ₀` to `S_N = Σ_χ χ(-1)·D_χ·conj(P_χ)` is exactly `D_{χ₀}·P_{χ₀}`;
* its normalized contribution to `T^×` is `D_{χ₀}·P_{χ₀} / φ(N)`.

No nonprincipal GRH bound and no Type-II estimate is claimed.
-/

namespace B1B1Port.MA11B

open scoped BigOperators
open B1B1Port.ATGTypeII B1B1Port.MA10 B1B1Port.MA8

noncomputable section

/-! ## Principal character values -/

/-- The principal Dirichlet character equals the indicator of coprimality with `N`. -/
lemma principal_apply (N s : ℕ) :
    (1 : DirichletCharacter ℂ N) (s : ZMod N) =
      if Nat.Coprime s N then (1 : ℂ) else 0 := by
  by_cases hs : Nat.Coprime s N
  · have hu : IsUnit (s : ZMod N) := (ZMod.isUnit_iff_coprime s N).mpr hs
    rw [ite_eq_left hs, MulChar.one_apply hu]
  · have hu : ¬ IsUnit (s : ZMod N) := fun h => hs ((ZMod.isUnit_iff_coprime s N).mp h)
    rw [ite_eq_right hs, MulChar.map_nonunit _ hu]

/-- `χ₀(-1) = 1`. -/
lemma principal_neg_one (N : ℕ) :
    (1 : DirichletCharacter ℂ N) (-1) = 1 := by
  exact MulChar.one_apply (isUnit_neg_one)

/-! ## The principal reflected-prime sum `P_{χ₀}` -/

/-- Exact unit-restricted formula for `P_{χ₀}`. -/
theorem Pchi_one_eq_sum_filter (N : ℕ) :
    Pchi N (1 : DirichletCharacter ℂ N) =
      ∑ s ∈ (reflectedRange N).filter (fun s => Nat.Coprime s N),
        (ArithmeticFunction.vonMangoldt s : ℂ) := by
  unfold Pchi
  calc
    (∑ s ∈ reflectedRange N,
        (ArithmeticFunction.vonMangoldt s : ℂ) *
          (1 : DirichletCharacter ℂ N) (s : ZMod N))
        = ∑ s ∈ reflectedRange N,
            if Nat.Coprime s N then
              (ArithmeticFunction.vonMangoldt s : ℂ)
            else 0 := by
            apply Finset.sum_congr rfl
            intro s _
            rw [principal_apply]
            split_ifs <;> simp
    _ = ∑ s ∈ (reflectedRange N).filter (fun s => Nat.Coprime s N),
          (ArithmeticFunction.vonMangoldt s : ℂ) := by
            rw [Finset.sum_filter]

/-- `P_{χ₀}` is the complex cast of the real unit-restricted sum. -/
theorem Pchi_one_eq_sum_real (N : ℕ) :
    Pchi N (1 : DirichletCharacter ℂ N) =
      ((∑ s ∈ (reflectedRange N).filter (fun s => Nat.Coprime s N),
        ArithmeticFunction.vonMangoldt s : ℝ) : ℂ) := by
  rw [Pchi_one_eq_sum_filter]
  exact (Complex.ofReal_sum _ _).symm

/-- `P_{χ₀}` is real and nonnegative. -/
lemma Pchi_one_real_nonneg (N : ℕ) :
    0 ≤ (Pchi N (1 : DirichletCharacter ℂ N)).re := by
  rw [Pchi_one_eq_sum_real]
  simp only [Complex.ofReal_re]
  exact Finset.sum_nonneg (fun s _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- `P_{χ₀}` is fixed by complex conjugation. -/
lemma star_Pchi_one (N : ℕ) :
    star (Pchi N (1 : DirichletCharacter ℂ N)) = Pchi N (1 : DirichletCharacter ℂ N) := by
  rw [Pchi_one_eq_sum_real]
  simp

/-- The norm of `P_{χ₀}` is its real part (which is nonnegative). -/
lemma norm_Pchi_one_eq_re (N : ℕ) :
    ‖Pchi N (1 : DirichletCharacter ℂ N)‖ =
      (Pchi N (1 : DirichletCharacter ℂ N)).re := by
  rw [Pchi_one_eq_sum_real]
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  exact abs_of_nonneg (Finset.sum_nonneg (fun s _ => ArithmeticFunction.vonMangoldt_nonneg))

/-! ## The principal Type-II sum `D_{χ₀}` -/

/-- Exact unit-restricted formula for `D_{χ₀}`. -/
theorem Dchi_one_eq_sum_filter (U N : ℕ) :
    Dchi U N (1 : DirichletCharacter ℂ N) =
      ∑ p ∈ (typeIIPairs U N).filter (fun p => Nat.Coprime (p.1 * p.2) N),
        ((truncatedMoebius U p.1 * ArithmeticFunction.vonMangoldt p.2 : ℝ) : ℂ) := by
  unfold Dchi
  calc
    (∑ p ∈ typeIIPairs U N,
        (truncatedMoebius U p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) *
          (1 : DirichletCharacter ℂ N) ((p.1 * p.2 : ℕ) : ZMod N))
        = ∑ p ∈ typeIIPairs U N,
            if Nat.Coprime (p.1 * p.2) N then
              ((truncatedMoebius U p.1 * ArithmeticFunction.vonMangoldt p.2 : ℝ) : ℂ)
            else 0 := by
            apply Finset.sum_congr rfl
            intro p _
            rw [principal_apply]
            split_ifs <;> simp [Complex.ofReal_mul]
    _ = ∑ p ∈ (typeIIPairs U N).filter (fun p => Nat.Coprime (p.1 * p.2) N),
          ((truncatedMoebius U p.1 * ArithmeticFunction.vonMangoldt p.2 : ℝ) : ℂ) := by
            rw [Finset.sum_filter]

/-- `D_{χ₀}` is the complex cast of the real signed unit-restricted sum. -/
theorem Dchi_one_eq_sum_real (U N : ℕ) :
    Dchi U N (1 : DirichletCharacter ℂ N) =
      ((∑ p ∈ (typeIIPairs U N).filter (fun p => Nat.Coprime (p.1 * p.2) N),
        truncatedMoebius U p.1 * ArithmeticFunction.vonMangoldt p.2 : ℝ) : ℂ) := by
  rw [Dchi_one_eq_sum_filter]
  exact (Complex.ofReal_sum _ _).symm

/-! ## The principal contribution to `S_N` and its normalized value -/

/-- The principal contribution `D_{χ₀}·P_{χ₀}` to `S_N`. -/
noncomputable def principalContribution (U N : ℕ) : ℂ :=
  Dchi U N (1 : DirichletCharacter ℂ N) * Pchi N (1 : DirichletCharacter ℂ N)

/-- The normalized principal contribution `D_{χ₀}·P_{χ₀}/φ(N)` to `T^×`. -/
noncomputable def principalNormalizedContribution (U N : ℕ) : ℂ :=
  principalContribution U N / (N.totient : ℂ)

/-- The principal summand of `S_N` is exactly `D_{χ₀}·P_{χ₀}`. -/
theorem principal_term_eq (U N : ℕ) :
    (1 : DirichletCharacter ℂ N) (-1) * Dchi U N (1 : DirichletCharacter ℂ N) *
        star (Pchi N (1 : DirichletCharacter ℂ N)) =
      principalContribution U N := by
  rw [principal_neg_one, star_Pchi_one, one_mul]
  rfl

/-- Splitting `S_N` into its principal summand and all nonprincipal characters. -/
theorem charCorrelation_split_principal (U N : ℕ) [Fact (1 < N)] :
    charCorrelation U N =
      principalContribution U N +
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N),
          χ (-1) * Dchi U N χ * star (Pchi N χ) := by
  unfold charCorrelation
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ N))]
  congr 1
  rw [principal_term_eq]

/-- The normalized principal contribution plus the normalized nonprincipal part equals `T^×`. -/
theorem unitTypeII_eq_principal_add_rest (U N : ℕ) [Fact (1 < N)] :
    (unitTypeIIAt U N : ℂ) =
      principalNormalizedContribution U N +
        (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N),
          χ (-1) * Dchi U N χ * star (Pchi N χ)) / (N.totient : ℂ) := by
  have hΦ : (N.totient : ℂ) ≠ 0 := by
    have hpos : 0 < N.totient := Nat.totient_pos.mpr (by
      have := Fact.out (p := 1 < N)
      omega)
    exact_mod_cast hpos.ne'
  have hbridge := charCorrelation_bridge U N
  have hsplit := charCorrelation_split_principal U N
  have hval := hbridge.symm.trans hsplit
  -- `Φ * T^× = principal + rest`; divide by `Φ`.
  have hmul : (N.totient : ℂ) * (unitTypeIIAt U N : ℂ) =
      principalContribution U N +
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N),
          χ (-1) * Dchi U N χ * star (Pchi N χ) := hval
  calc
    (unitTypeIIAt U N : ℂ)
        = ((N.totient : ℂ) * (unitTypeIIAt U N : ℂ)) / (N.totient : ℂ) := by
            field_simp [hΦ]
    _ = (principalContribution U N +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N),
            χ (-1) * Dchi U N χ * star (Pchi N χ)) / (N.totient : ℂ) := by
            rw [hmul]
    _ = principalNormalizedContribution U N +
          (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N),
            χ (-1) * Dchi U N χ * star (Pchi N χ)) / (N.totient : ℂ) := by
            rw [add_div]
            rfl

end

end B1B1Port.MA11B
