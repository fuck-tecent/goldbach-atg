import Mathlib
import atg_type_ii
import ma4_root_degree
import ma10_bridge

/-!
# MA8 §3: corrected perturbation and budget at `n = 2`

This file formalizes the conditional `n = 2` calculation of `ATG.md` MA8 §3:

* the exact degree-one readout on the prescribed two-equal-character support,
  `h₁(u) = 2·Σ_χ χ(-1)·(D_χ + u·e(χ))·conj(P_χ)`;
* the vanishing condition `h₁(-1) = 0` equivalent to
  `Σ_χ χ(-1)·e(χ)·conj(P_χ) = S_N = Φ·T^×(N)`;
* the corrected triangle-inequality perturbation bound
  `|T^×(N)|·exp(-H) ≤ ρ`, where `ρ` bounds `‖e χ‖` and `‖P_χ‖ ≤ exp H`;
* the `n = 2` budget implication
  `ΔP ≥ D+F+4+H - 1/2 log(2ΦNε)` with `P ≥ 0` and `Δ ≤ 1/2`
  giving `exp(H-P) ≤ 2ΦNε·exp(-(2D+2F+8+H))`;
* the combined bound
  `|S_N| ≤ 2Φ²Nε·exp(-(2D+2F+8)) ≤ 2Nε·exp(-(2F+8))`,
  the `T^×` and `rawTypeII` consequences, and the compatibility threshold
  `ε ≥ Φ·|T^×|·exp(2F+8)/(2N)`.

The hypotheses are stated abstractly; no Type-II estimate or existence claim is proved.
-/

namespace B1B1Port.MA8

open scoped BigOperators
open B1B1Port.ATGTypeII B1B1Port.MA4 B1B1Port.MA10

noncomputable section

/-! ## The signed character correlation and its MA10 bridge -/

/-- The signed character correlation `S_N = Σ_χ χ(-1)·D_χ·conj(P_χ)`. -/
noncomputable def charCorrelation (U N : ℕ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ N, χ (-1) * Dchi U N χ * star (Pchi N χ)

/-- `S_N = φ(N)·T^×(N)`, from MA10's character orthogonality. -/
theorem charCorrelation_bridge (U N : ℕ) [Fact (1 < N)] :
    charCorrelation U N = (N.totient : ℂ) * (unitTypeIIAt U N : ℂ) := by
  unfold charCorrelation
  exact sum_chars_bridge U N

/-- The number of Dirichlet characters mod `N` is `φ(N)`. -/
theorem card_dirichletCharacter (N : ℕ) [Fact (1 < N)] :
    Fintype.card (DirichletCharacter ℂ N) = N.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N

/-! ## The perturbed leg and the `n = 2` degree-one readout -/

/-- The perturbed bridge leg `a(χ) + u·e(χ)`, with the unit coordinate unchanged. -/
noncomputable def perturbationA (U N : ℕ) (e : DirichletCharacter ℂ N → ℂ) (u : ℂ) :
    Option (DirichletCharacter ℂ N) → ℂ
  | some χ => Dchi U N χ + u * e χ
  | none => 1

open Classical in
/-- At `n = 2` the only two-equal-character support tuples have both positions equal to
`χ`; the degree-one readout is `2·Σ_χ χ(-1)·(D_χ + u·e(χ))·conj(P_χ)`. -/
theorem splitDot_n2_perturbation (U N : ℕ) [Fact (1 < N)]
    (e : DirichletCharacter ℂ N → ℂ) (u : ℂ) :
    splitDot (signProbe (charSign N) 2) 1 (perturbationA U N e u) (bridgeB N) =
      (2 : ℂ) * ∑ χ : DirichletCharacter ℂ N,
        χ (-1) * (Dchi U N χ + u * e χ) * star (Pchi N χ) := by
  have h := splitDot_signProbe_one (charSign N) (perturbationA U N e u) (bridgeB N)
    (n := 2) rfl rfl
  rw [h]
  have hcoef : (((2 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) - 1)) = (2 : ℂ) := by norm_num
  rw [hcoef]
  have hsum : (∑ χ : DirichletCharacter ℂ N,
        (charSign N χ : ℂ) * perturbationA U N e u (some χ) * bridgeB N (some χ)) =
      ∑ χ : DirichletCharacter ℂ N,
        χ (-1) * (Dchi U N χ + u * e χ) * star (Pchi N χ) := by
    apply Finset.sum_congr rfl
    intro χ _
    rw [charSign_cast]
    simp [perturbationA, bridgeB]
  rw [hsum]

open Classical in
/-- The vanishing condition `h₁(-1) = 0` is equivalent to
`Σ_χ χ(-1)·e(χ)·conj(P_χ) = S_N`. -/
theorem n2_vanishing_iff (U N : ℕ) [Fact (1 < N)]
    (e : DirichletCharacter ℂ N → ℂ) :
    splitDot (signProbe (charSign N) 2) 1 (perturbationA U N e (-1)) (bridgeB N) = 0 ↔
      (∑ χ : DirichletCharacter ℂ N, χ (-1) * e χ * star (Pchi N χ)) =
        charCorrelation U N := by
  rw [splitDot_n2_perturbation]
  have hsum :
      (∑ χ : DirichletCharacter ℂ N,
          χ (-1) * (Dchi U N χ + (-1 : ℂ) * e χ) * star (Pchi N χ)) =
        charCorrelation U N -
          ∑ χ : DirichletCharacter ℂ N, χ (-1) * e χ * star (Pchi N χ) := by
    unfold charCorrelation
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro χ _
    ring
  rw [hsum]
  constructor
  · intro h
    have h' : charCorrelation U N -
        ∑ χ : DirichletCharacter ℂ N, χ (-1) * e χ * star (Pchi N χ) = 0 := by
      rcases mul_eq_zero.mp h with h0 | h0
      · norm_num at h0
      · exact h0
    exact (sub_eq_zero.mp h').symm
  · intro h
    rw [h]
    ring

/-! ## Triangle-inequality perturbation bound -/

open Classical in
/-- Triangle inequality over all characters:
if `‖e χ‖ ≤ ρ`, `‖P_χ‖ ≤ exp H` and the vanishing condition holds, then
`|S_N| ≤ ρ·φ(N)·exp H`. -/
theorem charCorrelation_norm_le_rho (U N : ℕ) [Fact (1 < N)]
    (e : DirichletCharacter ℂ N → ℂ) {ρ H : ℝ}
    (hρ0 : 0 ≤ ρ) (he : ∀ χ, ‖e χ‖ ≤ ρ)
    (hP : ∀ χ, ‖Pchi N χ‖ ≤ Real.exp H)
    (hvan : (∑ χ : DirichletCharacter ℂ N, χ (-1) * e χ * star (Pchi N χ)) =
      charCorrelation U N) :
    ‖charCorrelation U N‖ ≤ ρ * (N.totient : ℝ) * Real.exp H := by
  rw [← hvan]
  calc
    ‖∑ χ : DirichletCharacter ℂ N, χ (-1) * e χ * star (Pchi N χ)‖
        ≤ ∑ χ : DirichletCharacter ℂ N, ‖χ (-1) * e χ * star (Pchi N χ)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _χ : DirichletCharacter ℂ N, ρ * Real.exp H := by
          apply Finset.sum_le_sum
          intro χ _
          rw [norm_mul, norm_mul, DirichletCharacter.norm_neg_one, one_mul, norm_star]
          exact mul_le_mul (he χ) (hP χ) (norm_nonneg _) hρ0
    _ = (Fintype.card (DirichletCharacter ℂ N) : ℝ) * (ρ * Real.exp H) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ = ρ * (N.totient : ℝ) * Real.exp H := by
          rw [card_dirichletCharacter N]
          ring

/-- `‖S_N‖ = φ(N)·|T^×(N)|`. -/
theorem norm_charCorrelation_eq (U N : ℕ) [Fact (1 < N)] :
    ‖charCorrelation U N‖ = (N.totient : ℝ) * |unitTypeIIAt U N| := by
  rw [charCorrelation_bridge]
  rw [norm_mul, Complex.norm_natCast]
  congr 1
  rw [Complex.norm_real]
  rfl

/-- Corrected lower bound on `ρ = ‖e‖∞`:
`|T^×(N)|·exp(-H) ≤ ρ`. -/
theorem abs_unitTypeII_mul_exp_neg_le_rho (U N : ℕ) [Fact (1 < N)]
    (e : DirichletCharacter ℂ N → ℂ) {ρ H : ℝ}
    (hρ0 : 0 ≤ ρ) (he : ∀ χ, ‖e χ‖ ≤ ρ)
    (hP : ∀ χ, ‖Pchi N χ‖ ≤ Real.exp H)
    (hvan : (∑ χ : DirichletCharacter ℂ N, χ (-1) * e χ * star (Pchi N χ)) =
      charCorrelation U N) :
    |unitTypeIIAt U N| * Real.exp (-H) ≤ ρ := by
  have hcard_pos : 0 < (N.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by have := Fact.out (p := 1 < N); omega)
  have hExp_pos : 0 < Real.exp H := Real.exp_pos H
  have hbound := charCorrelation_norm_le_rho U N e hρ0 he hP hvan
  rw [norm_charCorrelation_eq] at hbound
  have hmul : (N.totient : ℝ) * |unitTypeIIAt U N| * Real.exp (-H) ≤
      ρ * (N.totient : ℝ) * Real.exp H * Real.exp (-H) := by
    gcongr
  have hcancel : Real.exp H * Real.exp (-H) = 1 := by
    rw [← Real.exp_add]
    simp
  have hmul' : (N.totient : ℝ) * |unitTypeIIAt U N| * Real.exp (-H) ≤
      ρ * (N.totient : ℝ) := by
    calc
      (N.totient : ℝ) * |unitTypeIIAt U N| * Real.exp (-H)
          ≤ ρ * (N.totient : ℝ) * Real.exp H * Real.exp (-H) := hmul
      _ = ρ * (N.totient : ℝ) := by
            rw [mul_assoc (ρ * (N.totient : ℝ)) (Real.exp H) (Real.exp (-H)), hcancel, mul_one]
  have hgoal : (N.totient : ℝ) * (|unitTypeIIAt U N| * Real.exp (-H)) ≤
      (N.totient : ℝ) * ρ := by
    calc
      (N.totient : ℝ) * (|unitTypeIIAt U N| * Real.exp (-H))
          = (N.totient : ℝ) * |unitTypeIIAt U N| * Real.exp (-H) := by ring
      _ ≤ ρ * (N.totient : ℝ) := hmul'
      _ = (N.totient : ℝ) * ρ := by ring
  exact le_of_mul_le_mul_left hgoal hcard_pos

/-! ## The `n = 2` budget implication -/

/-- From the exact `n = 2` budget inequality, with `P ≥ 0`, `Δ ≤ 1/2`,
`exp(H-P) ≤ 2ΦNε·exp(-(2D+2F+8+H))`. -/
theorem exp_H_sub_P_le_of_budget {D F H P Δ ε Φ N : ℝ}
    (hε : 0 < ε) (hΦ : 0 < Φ) (hN : 0 < N)
    (hP0 : 0 ≤ P) (hΔ : Δ ≤ 1 / 2)
    (hbudget : Δ * P ≥ D + F + 4 + H - (1 / 2) * Real.log (2 * Φ * N * ε)) :
    Real.exp (H - P) ≤ 2 * Φ * N * ε * Real.exp (-(2 * D + 2 * F + 8 + H)) := by
  have hpos : 0 < 2 * Φ * N * ε := by positivity
  have h2ΔP : 2 * Δ * P ≤ P := by
    have hmul : P * (2 * Δ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hP0 (by linarith)
    nlinarith
  have hPge : 2 * D + 2 * F + 8 + 2 * H - Real.log (2 * Φ * N * ε) ≤ P := by
    have h2 : 2 * (Δ * P) ≥ 2 * (D + F + 4 + H) - Real.log (2 * Φ * N * ε) := by
      nlinarith
    nlinarith
  have hexp_le : Real.exp (H - P) ≤
      Real.exp (Real.log (2 * Φ * N * ε) - (2 * D + 2 * F + 8 + H)) := by
    apply Real.exp_le_exp.mpr
    linarith
  refine hexp_le.trans ?_
  rw [Real.exp_sub, Real.exp_log hpos, div_eq_mul_inv, ← Real.exp_neg]

/-! ## Combining perturbation and budget bounds -/

/-- Combining the triangle bound, `ρ ≤ exp(H-P)`, and the budget implication:
`‖S_N‖ ≤ 2Φ²Nε·exp(-(2D+2F+8))`. -/
theorem charCorrelation_norm_le_budget (U N : ℕ) [Fact (1 < N)]
    (e : DirichletCharacter ℂ N → ℂ) {D F H P Δ ε ρ : ℝ}
    (hε : 0 < ε) (hN : 0 < (N : ℝ)) (hΦ : 0 < (N.totient : ℝ))
    (hP0 : 0 ≤ P) (hΔ : Δ ≤ 1 / 2) (hρ0 : 0 ≤ ρ)
    (he : ∀ χ, ‖e χ‖ ≤ ρ)
    (hP : ∀ χ, ‖Pchi N χ‖ ≤ Real.exp H)
    (hvan : (∑ χ : DirichletCharacter ℂ N, χ (-1) * e χ * star (Pchi N χ)) =
      charCorrelation U N)
    (hbudget : Δ * P ≥ D + F + 4 + H - (1 / 2) * Real.log (2 * (N.totient : ℝ) * N * ε))
    (herror : ρ ≤ Real.exp (H - P)) :
    ‖charCorrelation U N‖ ≤
      2 * (N.totient : ℝ) ^ 2 * (N : ℝ) * ε * Real.exp (-(2 * D + 2 * F + 8)) := by
  have htri := charCorrelation_norm_le_rho U N e hρ0 he hP hvan
  have hbud := exp_H_sub_P_le_of_budget (D := D) (F := F) (H := H) (P := P)
    (Δ := Δ) (ε := ε) (Φ := (N.totient : ℝ)) (N := (N : ℝ))
    hε hΦ hN hP0 hΔ hbudget
  have hExp_pos : 0 < Real.exp H := Real.exp_pos H
  have hstep1 : ρ * (N.totient : ℝ) * Real.exp H ≤
      Real.exp (H - P) * (N.totient : ℝ) * Real.exp H := by
    gcongr
  have hstep2 : Real.exp (H - P) * (N.totient : ℝ) * Real.exp H ≤
      (2 * (N.totient : ℝ) * (N : ℝ) * ε *
        Real.exp (-(2 * D + 2 * F + 8 + H))) * (N.totient : ℝ) * Real.exp H := by
    gcongr
  have hcalc : (2 * (N.totient : ℝ) * (N : ℝ) * ε *
        Real.exp (-(2 * D + 2 * F + 8 + H))) * (N.totient : ℝ) * Real.exp H =
      2 * (N.totient : ℝ) ^ 2 * (N : ℝ) * ε *
        Real.exp (-(2 * D + 2 * F + 8)) := by
    have hexp_cancel : Real.exp (-(2 * D + 2 * F + 8 + H)) * Real.exp H =
        Real.exp (-(2 * D + 2 * F + 8)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (2 * (N.totient : ℝ) * (N : ℝ) * ε *
          Real.exp (-(2 * D + 2 * F + 8 + H))) * (N.totient : ℝ) * Real.exp H
          = 2 * (N.totient : ℝ) ^ 2 * (N : ℝ) * ε *
              (Real.exp (-(2 * D + 2 * F + 8 + H)) * Real.exp H) := by ring
      _ = 2 * (N.totient : ℝ) ^ 2 * (N : ℝ) * ε *
              Real.exp (-(2 * D + 2 * F + 8)) := by rw [hexp_cancel]
  exact (htri.trans hstep1).trans (hstep2.trans (le_of_eq hcalc))

/-- Using `exp D ≥ Φ`, the preceding bound becomes
`‖S_N‖ ≤ 2Nε·exp(-(2F+8))`. -/
theorem charCorrelation_norm_le_budget_sharp (U N : ℕ) [Fact (1 < N)]
    (e : DirichletCharacter ℂ N → ℂ) {D F H P Δ ε ρ : ℝ}
    (hε : 0 < ε) (hN : 0 < (N : ℝ)) (hΦ : 0 < (N.totient : ℝ))
    (hP0 : 0 ≤ P) (hΔ : Δ ≤ 1 / 2) (hρ0 : 0 ≤ ρ)
    (he : ∀ χ, ‖e χ‖ ≤ ρ)
    (hP : ∀ χ, ‖Pchi N χ‖ ≤ Real.exp H)
    (hvan : (∑ χ : DirichletCharacter ℂ N, χ (-1) * e χ * star (Pchi N χ)) =
      charCorrelation U N)
    (hbudget : Δ * P ≥ D + F + 4 + H - (1 / 2) * Real.log (2 * (N.totient : ℝ) * N * ε))
    (herror : ρ ≤ Real.exp (H - P))
    (hD : (N.totient : ℝ) ≤ Real.exp D) :
    ‖charCorrelation U N‖ ≤ 2 * (N : ℝ) * ε * Real.exp (-(2 * F + 8)) := by
  have h1 := charCorrelation_norm_le_budget U N e hε hN hΦ hP0 hΔ hρ0 he hP hvan hbudget herror
  have hExpD_pos : 0 < Real.exp D := Real.exp_pos D
  have hratio : ((N.totient : ℝ) * Real.exp (-D)) ^ 2 ≤ 1 := by
    have hfac : (N.totient : ℝ) * Real.exp (-D) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right hD (le_of_lt (Real.exp_pos (-D)))
      rwa [show Real.exp D * Real.exp (-D) = 1 by
        rw [← Real.exp_add]
        simp] at hm
    nlinarith [mul_nonneg (mul_nonneg (le_of_lt hΦ) (le_of_lt (Real.exp_pos (-D))))
      (by positivity : (0 : ℝ) ≤ 1)]
  have hfactor : (N.totient : ℝ) ^ 2 * Real.exp (-(2 * D + 2 * F + 8)) ≤
      Real.exp (-(2 * F + 8)) := by
    have hrewrite : (N.totient : ℝ) ^ 2 * Real.exp (-(2 * D + 2 * F + 8)) =
        ((N.totient : ℝ) * Real.exp (-D)) ^ 2 * Real.exp (-(2 * F + 8)) := by
      rw [show Real.exp (-(2 * D + 2 * F + 8)) =
          Real.exp (-2 * D) * Real.exp (-(2 * F + 8)) by
        rw [← Real.exp_add]
        congr 1
        ring]
      rw [show Real.exp (-2 * D) = Real.exp (-D) ^ 2 by
        rw [sq, ← Real.exp_add]
        congr 1
        ring]
      ring
    rw [hrewrite]
    exact mul_le_of_le_one_left (le_of_lt (Real.exp_pos (-(2 * F + 8)))) hratio
  calc
    ‖charCorrelation U N‖
        ≤ 2 * (N.totient : ℝ) ^ 2 * (N : ℝ) * ε * Real.exp (-(2 * D + 2 * F + 8)) := h1
    _ = 2 * (N : ℝ) * ε * ((N.totient : ℝ) ^ 2 * Real.exp (-(2 * D + 2 * F + 8))) := by
          ring
    _ ≤ 2 * (N : ℝ) * ε * Real.exp (-(2 * F + 8)) := by
          gcongr

/-- The `T^×` bound:
`|T^×(N)| ≤ (2N/Φ)·ε·exp(-(2F+8))`. -/
theorem abs_unitTypeII_le_budget (U N : ℕ) [Fact (1 < N)]
    (e : DirichletCharacter ℂ N → ℂ) {D F H P Δ ε ρ : ℝ}
    (hε : 0 < ε) (hN : 0 < (N : ℝ)) (hΦ : 0 < (N.totient : ℝ))
    (hP0 : 0 ≤ P) (hΔ : Δ ≤ 1 / 2) (hρ0 : 0 ≤ ρ)
    (he : ∀ χ, ‖e χ‖ ≤ ρ)
    (hP : ∀ χ, ‖Pchi N χ‖ ≤ Real.exp H)
    (hvan : (∑ χ : DirichletCharacter ℂ N, χ (-1) * e χ * star (Pchi N χ)) =
      charCorrelation U N)
    (hbudget : Δ * P ≥ D + F + 4 + H - (1 / 2) * Real.log (2 * (N.totient : ℝ) * N * ε))
    (herror : ρ ≤ Real.exp (H - P))
    (hD : (N.totient : ℝ) ≤ Real.exp D) :
    |unitTypeIIAt U N| ≤ (2 * (N : ℝ) / (N.totient : ℝ)) * ε * Real.exp (-(2 * F + 8)) := by
  have hbound := charCorrelation_norm_le_budget_sharp U N e hε hN hΦ hP0 hΔ hρ0 he hP hvan
    hbudget herror hD
  rw [norm_charCorrelation_eq] at hbound
  have hdiv := le_of_mul_le_mul_left
    (show (N.totient : ℝ) * |unitTypeIIAt U N| ≤
        (N.totient : ℝ) * ((2 * (N : ℝ) / (N.totient : ℝ)) * ε * Real.exp (-(2 * F + 8))) by
      calc
        (N.totient : ℝ) * |unitTypeIIAt U N|
            ≤ 2 * (N : ℝ) * ε * Real.exp (-(2 * F + 8)) := hbound
        _ = (N.totient : ℝ) * ((2 * (N : ℝ) / (N.totient : ℝ)) * ε *
              Real.exp (-(2 * F + 8))) := by
              field_simp [ne_of_gt hΦ])
    hΦ
  exact hdiv

/-- The `rawTypeII` consequence:
`|rawTypeIIAt U N| ≤ |R_N| + (2N/Φ)·ε·exp(-(2F+8))`. -/
theorem abs_rawTypeIIAt_le_budget (U N : ℕ) [Fact (1 < N)]
    (e : DirichletCharacter ℂ N → ℂ) {D F H P Δ ε ρ : ℝ}
    (hε : 0 < ε) (hN : 0 < (N : ℝ)) (hΦ : 0 < (N.totient : ℝ))
    (hP0 : 0 ≤ P) (hΔ : Δ ≤ 1 / 2) (hρ0 : 0 ≤ ρ)
    (he : ∀ χ, ‖e χ‖ ≤ ρ)
    (hP : ∀ χ, ‖Pchi N χ‖ ≤ Real.exp H)
    (hvan : (∑ χ : DirichletCharacter ℂ N, χ (-1) * e χ * star (Pchi N χ)) =
      charCorrelation U N)
    (hbudget : Δ * P ≥ D + F + 4 + H - (1 / 2) * Real.log (2 * (N.totient : ℝ) * N * ε))
    (herror : ρ ≤ Real.exp (H - P))
    (hD : (N.totient : ℝ) ≤ Real.exp D) :
    |rawTypeIIAt U N| ≤ |nonUnitTypeIIAt U N| +
      (2 * (N : ℝ) / (N.totient : ℝ)) * ε * Real.exp (-(2 * F + 8)) := by
  have hT := abs_unitTypeII_le_budget U N e hε hN hΦ hP0 hΔ hρ0 he hP hvan hbudget herror hD
  have hsplit := rawTypeIIAt_eq_unit_add_nonUnit U N
  have htri : |rawTypeIIAt U N| ≤ |unitTypeIIAt U N| + |nonUnitTypeIIAt U N| := by
    rw [hsplit]
    exact abs_add_le _ _
  linarith

/-- At the cutoff of `rawTypeII`, the same bound with `R_N = nonUnitTypeII N`. -/
theorem abs_rawTypeII_le_budget (N : ℕ) [Fact (1 < N)]
    (e : DirichletCharacter ℂ N → ℂ) {D F H P Δ ε ρ : ℝ}
    (hε : 0 < ε) (hN : 0 < (N : ℝ)) (hΦ : 0 < (N.totient : ℝ))
    (hP0 : 0 ≤ P) (hΔ : Δ ≤ 1 / 2) (hρ0 : 0 ≤ ρ)
    (he : ∀ χ, ‖e χ‖ ≤ ρ)
    (hP : ∀ χ, ‖Pchi N χ‖ ≤ Real.exp H)
    (hvan : (∑ χ : DirichletCharacter ℂ N, χ (-1) * e χ * star (Pchi N χ)) =
      charCorrelation (cutU N) N)
    (hbudget : Δ * P ≥ D + F + 4 + H - (1 / 2) * Real.log (2 * (N.totient : ℝ) * N * ε))
    (herror : ρ ≤ Real.exp (H - P))
    (hD : (N.totient : ℝ) ≤ Real.exp D) :
    |rawTypeII N| ≤ |nonUnitTypeII N| +
      (2 * (N : ℝ) / (N.totient : ℝ)) * ε * Real.exp (-(2 * F + 8)) := by
  have hT := abs_unitTypeII_le_budget (cutU N) N e hε hN hΦ hP0 hΔ hρ0 he hP hvan hbudget
    herror hD
  have hsplit := rawTypeII_eq_unit_add_nonUnit N
  have htri : |rawTypeII N| ≤ |unitTypeII N| + |nonUnitTypeII N| := by
    rw [hsplit]
    exact abs_add_le _ _
  have hT' : |unitTypeII N| ≤
      (2 * (N : ℝ) / (N.totient : ℝ)) * ε * Real.exp (-(2 * F + 8)) := hT
  linarith

/-- Compatibility threshold: the fixed `n = 2` package requires
`Φ·|T^×|·exp(2F+8)/(2N) ≤ ε`. -/
theorem compatibility_threshold (U N : ℕ) [Fact (1 < N)]
    (e : DirichletCharacter ℂ N → ℂ) {D F H P Δ ε ρ : ℝ}
    (hε : 0 < ε) (hN : 0 < (N : ℝ)) (hΦ : 0 < (N.totient : ℝ))
    (hP0 : 0 ≤ P) (hΔ : Δ ≤ 1 / 2) (hρ0 : 0 ≤ ρ)
    (he : ∀ χ, ‖e χ‖ ≤ ρ)
    (hP : ∀ χ, ‖Pchi N χ‖ ≤ Real.exp H)
    (hvan : (∑ χ : DirichletCharacter ℂ N, χ (-1) * e χ * star (Pchi N χ)) =
      charCorrelation U N)
    (hbudget : Δ * P ≥ D + F + 4 + H - (1 / 2) * Real.log (2 * (N.totient : ℝ) * N * ε))
    (herror : ρ ≤ Real.exp (H - P))
    (hD : (N.totient : ℝ) ≤ Real.exp D) :
    (N.totient : ℝ) * |unitTypeIIAt U N| * Real.exp (2 * F + 8) / (2 * (N : ℝ)) ≤ ε := by
  have hT := abs_unitTypeII_le_budget U N e hε hN hΦ hP0 hΔ hρ0 he hP hvan hbudget herror hD
  have hprod : (N.totient : ℝ) * |unitTypeIIAt U N| * Real.exp (2 * F + 8) ≤
      2 * (N : ℝ) * ε := by
    have hcancel : Real.exp (-(2 * F + 8)) * Real.exp (2 * F + 8) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      (N.totient : ℝ) * |unitTypeIIAt U N| * Real.exp (2 * F + 8)
          ≤ (N.totient : ℝ) * ((2 * (N : ℝ) / (N.totient : ℝ)) * ε *
              Real.exp (-(2 * F + 8))) * Real.exp (2 * F + 8) := by
                gcongr
      _ = 2 * (N : ℝ) * ε := by
            have hrewrite : (N.totient : ℝ) * ((2 * (N : ℝ) / (N.totient : ℝ)) * ε *
                  Real.exp (-(2 * F + 8))) * Real.exp (2 * F + 8) =
                (N.totient : ℝ) * (2 * (N : ℝ) / (N.totient : ℝ)) * ε *
                  (Real.exp (-(2 * F + 8)) * Real.exp (2 * F + 8)) := by ring
            rw [hrewrite, hcancel]
            field_simp [ne_of_gt hΦ]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))).mpr (by linarith)

end

end B1B1Port.MA8
