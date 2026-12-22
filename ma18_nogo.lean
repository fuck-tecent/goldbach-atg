import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerLocal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# MA18 — kernel-checked core of the `ATG-bridge` §05 normalized-budget no-go

This file formalizes the load-bearing analytic content of the theorem in `ATG-bridge.tex` §05
(audited in `ATG.md` MA18):

> Fix `N` and `ε > 0`. For entry-lift instances with `1 ≤ θ·n` and the single-filler bridge
> support, if `|s| → ∞` and the normalized budget
> `P ≥ K + (n−2)·ln 2 + ln(|s|/(ε·N·φ(N)))` holds, then `s·L/C_N → 0`.

with `L = splitDot f 1 a b`, `C_N = n·(n−1)·φ(N)` and `K = n·(D+F+H)`.

Kernel-checked here:

* `rate_forces_theta_lt_quarter` / `rate_forces_n_ge_five` — the rate condition with `g ≤ d`
  forces `θ < 1/4`, hence `n ≥ 5` from `1 ≤ θ·n`;
* `splitPower_one_eq` — the derivative form
  `splitPower n 1 a b i = Σ_k b(i k)·∏_{l ≠ k} a(i l)`;
* `norm_prod_erase_le` — the single-slot estimate: with at least `n−3` undifferentiated fillers
  bounded by `e^{H−P}` and the remaining slots by `e^{H}`, the product over `univ.erase k` is at
  most `e^{(n−1)H − (n−3)P}`;
* `ma18_derivative_bound` — the central estimate
  `‖splitDot f 1 a b‖ ≤ n·e^{n(D+F+H) − (n−3)P}`, for any probe whose support has at least `n−2`
  copies of the filler in every word;
* `ma18_normalized_bound` — the substitution of the normalized budget:
  `|s|·‖L‖/(n(n−1)φ(N)) ≤ ε·N/((n−1)·2^(n−2))·e^{−(n−4)P}`;
* `ma18_nogo_tendsto` — the conclusion: along any family with `|s| → ∞` satisfying the budget,
  `s·L/(n(n−1)φ(N)) → 0`.

The framework-facing inputs are taken as hypotheses, exactly as in the paper statement:
`a₀ u = 0` (the "consequence for the filler" of `ATG-bridge.tex` §04, which uses the order-2
vanishing along the target direction) and the proximity `‖a i − a₀ i‖ ≤ e^{H−P}`, which together
give `‖a u‖ ≤ e^{H−P}`. The price-side facts (`ATG-bridge.tex` §02, and the target-test price bound
of §04) remain paper-level, as does the derivation of `a₀ u = 0` itself.
-/

open OAI.NumberTheory.Transcendence.Tensor.Dual
open Finset

namespace MA18NoGo

set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1000000

noncomputable section

/-! ## The rate condition -/

/-- The rate condition `2·d·θ + 400·√θ ≤ g/2` with `g ≤ d` forces `θ < 1/4`. -/
theorem rate_forces_theta_lt_quarter {d g θ : ℝ} (hg : 0 < g) (hgd : g ≤ d)
    (hrate : 2 * d * θ + 400 * Real.sqrt θ ≤ g / 2) : θ < 1 / 4 := by
  by_cases hθneg : θ < 0
  · linarith
  · have hθ0' : 0 ≤ θ := by linarith
    have hstep : 2 * g * θ + 400 * Real.sqrt θ ≤ g / 2 := by
      have h1 : 2 * g * θ ≤ 2 * d * θ := by nlinarith
      linarith
    by_contra h
    have hge : 1 / 4 ≤ θ := by linarith
    have hsqrt : 0 ≤ Real.sqrt θ := Real.sqrt_nonneg θ
    have hle : 400 * Real.sqrt θ ≤ 0 := by nlinarith
    have hzero : Real.sqrt θ = 0 := by linarith
    have hθ0 : θ = 0 := Real.sqrt_eq_zero hθ0' |>.mp hzero
    linarith

/-- With `1 ≤ θ·n` and `θ < 1/4`, the copy number satisfies `n ≥ 5`. -/
theorem rate_forces_n_ge_five {θ : ℝ} {n : ℕ} (hθ : θ < 1 / 4) (hn : 1 ≤ θ * (n : ℝ)) :
    5 ≤ n := by
  by_contra h
  have hle : (n : ℝ) ≤ 4 := by exact_mod_cast (Nat.lt_succ_iff.mp (Nat.lt_of_not_le h))
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · norm_num at hn
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have : θ * (n : ℝ) < 1 := by nlinarith
    linarith

/-! ## The derivative estimate -/

section Estimate

variable {I : Type*}

/-- The derivative form of the first split power. -/
lemma splitPower_one_eq (n : ℕ) (a b : I → ℂ) (i : Fin n → I) :
    splitPower n 1 a b i = ∑ k, b (i k) * ∏ l ∈ univ.erase k, a (i l) := by
  rw [splitPower_sum]
  have hpow : (univ : Finset (Fin n)).powersetCard 1 =
      univ.image (fun k : Fin n => ({k} : Finset (Fin n))) := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
      Finset.mem_univ, Finset.card_eq_one]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
  rw [hpow, Finset.sum_image (fun k _ k' _ h => Finset.singleton_injective h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.sdiff_singleton_eq_erase]

variable [DecidableEq I]

/-- Single-slot product estimate. If at least `n−3` of the positions `l ≠ k` carry the filler `u`,
whose value is bounded by `e^{H−P}`, and all values are bounded by `e^{H}`, then the product over
`univ.erase k` is at most `e^{(n−1)H − (n−3)P}`. -/
lemma norm_prod_erase_le {n : ℕ} {u : I} (a : I → ℂ) (i : Fin n → I) (k : Fin n)
    {H P : ℝ} (hP : 0 ≤ P) (ha : ∀ j, ‖a j‖ ≤ Real.exp H)
    (hau : ‖a u‖ ≤ Real.exp (H - P))
    (hcard : n - 3 ≤ ((univ.erase k).filter (fun l => i l = u)).card) :
    ‖∏ l ∈ univ.erase k, a (i l)‖ ≤
      Real.exp (((n - 1 : ℕ) : ℝ) * H - ((n - 3 : ℕ) : ℝ) * P) := by
  rw [norm_prod]
  set s := univ.erase k
  set s₁ := s.filter (fun l => i l = u)
  set s₂ := s.filter (fun l => ¬ i l = u)
  have hsplit : (∏ l ∈ s, ‖a (i l)‖) = (∏ l ∈ s₁, ‖a (i l)‖) * (∏ l ∈ s₂, ‖a (i l)‖) :=
    (Finset.prod_filter_mul_prod_filter_not s (fun l => i l = u) (fun l => ‖a (i l)‖)).symm
  have h₁ : (∏ l ∈ s₁, ‖a (i l)‖) ≤ Real.exp (s₁.card * (H - P)) := by
    calc (∏ l ∈ s₁, ‖a (i l)‖)
        ≤ ∏ _l ∈ s₁, Real.exp (H - P) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
          intro l hl
          have hl' : i l = u := (Finset.mem_filter.mp hl).2
          rw [hl']; exact hau
      _ = Real.exp (H - P) ^ s₁.card := by simp [Finset.prod_const]
      _ = Real.exp (s₁.card * (H - P)) := (Real.exp_nat_mul (H - P) s₁.card).symm
  have h₂ : (∏ l ∈ s₂, ‖a (i l)‖) ≤ Real.exp (s₂.card * H) := by
    calc (∏ l ∈ s₂, ‖a (i l)‖)
        ≤ ∏ _l ∈ s₂, Real.exp H :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => ha (i l))
      _ = Real.exp H ^ s₂.card := by simp [Finset.prod_const]
      _ = Real.exp (s₂.card * H) := (Real.exp_nat_mul H s₂.card).symm
  have hcards : s₁.card + s₂.card = s.card :=
    Finset.card_filter_add_card_filter_not (fun l => i l = u)
  have hscard : s.card = n - 1 := by
    simp [s, Finset.card_erase_of_mem (Finset.mem_univ k)]
  have hsum : s₁.card * (H - P) + s₂.card * H =
      ((n - 1 : ℕ) : ℝ) * H - s₁.card * P := by
    have hnat : (n - 1 : ℕ) = s₁.card + s₂.card := by rw [← hscard, ← hcards]
    have hcast : ((n - 1 : ℕ) : ℝ) = (s₁.card : ℝ) + (s₂.card : ℝ) := by exact_mod_cast hnat
    rw [hcast]; ring
  have hkey : ((n - 1 : ℕ) : ℝ) * H - s₁.card * P ≤
      ((n - 1 : ℕ) : ℝ) * H - ((n - 3 : ℕ) : ℝ) * P := by
    have hcard' : ((n - 3 : ℕ) : ℝ) ≤ (s₁.card : ℝ) := by exact_mod_cast hcard
    nlinarith
  calc (∏ l ∈ s, ‖a (i l)‖)
      = (∏ l ∈ s₁, ‖a (i l)‖) * (∏ l ∈ s₂, ‖a (i l)‖) := hsplit
    _ ≤ Real.exp (s₁.card * (H - P)) * Real.exp (s₂.card * H) :=
        mul_le_mul h₁ h₂ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (s₁.card * (H - P) + s₂.card * H) := (Real.exp_add _ _).symm
    _ = Real.exp (((n - 1 : ℕ) : ℝ) * H - s₁.card * P) := by rw [hsum]
    _ ≤ Real.exp (((n - 1 : ℕ) : ℝ) * H - ((n - 3 : ℕ) : ℝ) * P) := Real.exp_le_exp.mpr hkey

variable [Fintype I]

/-- The theorem's central estimate. With a probe whose support has at least `n−2` copies of the
filler in every word, a filler value bounded by `e^{H−P}`, and all values bounded by `e^{H}`,

`‖splitDot f 1 a b‖ ≤ n · e^{n(D+F+H) − (n−3)P}`. -/
theorem ma18_derivative_bound {n : ℕ} (hn : 3 ≤ n) {u : I} (f : (Fin n → I) → ℤ)
    (hsf : ∀ i, f i ≠ 0 → n - 2 ≤ (univ.filter (fun l => i l = u)).card)
    {a a₀ b : I → ℂ} {D F H P : ℝ}
    (hD : (Fintype.card I : ℝ) ≤ Real.exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ Real.exp (F * (n : ℝ)))
    (ha : ∀ j, ‖a j‖ ≤ Real.exp H)
    (hb : ∀ j, ‖b j‖ ≤ Real.exp H)
    (ha₀ : a₀ u = 0)
    (hprox : ∀ j, ‖a j - a₀ j‖ ≤ Real.exp (H - P))
    (hP : 0 ≤ P) :
    ‖splitDot f 1 a b‖ ≤
      (n : ℝ) * Real.exp ((n : ℝ) * (D + F + H) - ((n - 3 : ℕ) : ℝ) * P) := by
  set E := Real.exp (((n - 1 : ℕ) : ℝ) * H - ((n - 3 : ℕ) : ℝ) * P)
  have hau : ‖a u‖ ≤ Real.exp (H - P) := by
    have h : ‖a u‖ = ‖a u - a₀ u‖ := by rw [ha₀, sub_zero]
    rw [h]; exact hprox u
  have hterm : ∀ i k, f i ≠ 0 →
      ‖(f i : ℂ) * (b (i k) * ∏ l ∈ univ.erase k, a (i l))‖ ≤
        Real.exp (F * (n : ℝ)) * (Real.exp H * E) := by
    intro i k hfi
    have hcard : n - 3 ≤ ((univ.erase k).filter (fun l => i l = u)).card := by
      have hsub : (univ.erase k).filter (fun l => i l = u) =
          (univ.filter (fun l => i l = u)).erase k := by
        ext l; simp [Finset.mem_filter, Finset.mem_erase, and_comm]
      rw [hsub]
      have h1 : ((univ.filter (fun l => i l = u)).erase k).card + 1 ≥
          (univ.filter (fun l => i l = u)).card := by
        by_cases hk : k ∈ univ.filter (fun l => i l = u)
        · rw [Finset.card_erase_of_mem hk]; omega
        · rw [Finset.erase_eq_of_notMem hk]; omega
      have h2 := hsf i hfi
      omega
    have hprod := norm_prod_erase_le a i k hP ha hau hcard
    rw [norm_mul, norm_mul]
    calc ‖(f i : ℂ)‖ * (‖b (i k)‖ * ‖∏ l ∈ univ.erase k, a (i l)‖)
        ≤ |(f i : ℝ)| * (Real.exp H * E) := by
          refine mul_le_mul ?_ (mul_le_mul (hb (i k)) hprod (norm_nonneg _) (Real.exp_pos _).le)
            (by positivity) (by positivity)
          rw [Complex.norm_intCast]
      _ ≤ Real.exp (F * (n : ℝ)) * (Real.exp H * E) :=
          mul_le_mul_of_nonneg_right (hf i) (by positivity)
  have hword : ∀ i, ‖(f i : ℂ) * splitPower n 1 a b i‖ ≤
      Real.exp (F * (n : ℝ)) * ((n : ℝ) * (Real.exp H * E)) := by
    intro i
    by_cases hfi : f i = 0
    · rw [hfi]; simp only [Int.cast_zero, zero_mul, norm_zero]
      positivity
    · have h1 : ‖(f i : ℂ) * splitPower n 1 a b i‖ =
          ‖∑ k, (f i : ℂ) * (b (i k) * ∏ l ∈ univ.erase k, a (i l))‖ := by
        rw [splitPower_one_eq, Finset.mul_sum]
      rw [h1]
      calc ‖∑ k, (f i : ℂ) * (b (i k) * ∏ l ∈ univ.erase k, a (i l))‖
          ≤ ∑ k, ‖(f i : ℂ) * (b (i k) * ∏ l ∈ univ.erase k, a (i l))‖ := norm_sum_le _ _
        _ ≤ ∑ _k, Real.exp (F * (n : ℝ)) * (Real.exp H * E) :=
            Finset.sum_le_sum (fun k _ => hterm i k hfi)
        _ = Real.exp (F * (n : ℝ)) * ((n : ℝ) * (Real.exp H * E)) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcard_words : (Fintype.card (Fin n → I) : ℝ) ≤ Real.exp ((n : ℝ) * D) := by
    have hc : (Fintype.card (Fin n → I) : ℝ) = (Fintype.card I : ℝ) ^ n := by
      simp
    rw [hc]
    calc (Fintype.card I : ℝ) ^ n ≤ (Real.exp D) ^ n :=
          pow_le_pow_left₀ (by positivity) hD n
      _ = Real.exp ((n : ℝ) * D) := by rw [← Real.exp_nat_mul]
  have htot : ‖splitDot f 1 a b‖ ≤
      Real.exp ((n : ℝ) * D) * (Real.exp (F * (n : ℝ)) * ((n : ℝ) * (Real.exp H * E))) := by
    rw [splitDot_sum]
    calc ‖∑ i, (f i : ℂ) * splitPower n 1 a b i‖
        ≤ ∑ i, ‖(f i : ℂ) * splitPower n 1 a b i‖ := norm_sum_le _ _
      _ ≤ ∑ _i, Real.exp (F * (n : ℝ)) * ((n : ℝ) * (Real.exp H * E)) :=
            Finset.sum_le_sum fun i _ => hword i
      _ = (Fintype.card (Fin n → I) : ℝ) *
            (Real.exp (F * (n : ℝ)) * ((n : ℝ) * (Real.exp H * E))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp ((n : ℝ) * D) *
            (Real.exp (F * (n : ℝ)) * ((n : ℝ) * (Real.exp H * E))) :=
            mul_le_mul_of_nonneg_right hcard_words (by positivity)
  have hexp_id : (n : ℝ) * D + (F * (n : ℝ) +
      (H + (((n - 1 : ℕ) : ℝ) * H - ((n - 3 : ℕ) : ℝ) * P))) =
      (n : ℝ) * (D + F + H) - ((n - 3 : ℕ) : ℝ) * P := by
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hn1]; ring
  have hexp : Real.exp ((n : ℝ) * D) * (Real.exp (F * (n : ℝ)) * (Real.exp H * E)) =
      Real.exp ((n : ℝ) * (D + F + H) - ((n - 3 : ℕ) : ℝ) * P) := by
    calc Real.exp ((n : ℝ) * D) * (Real.exp (F * (n : ℝ)) * (Real.exp H * E))
        = Real.exp ((n : ℝ) * D) * (Real.exp (F * (n : ℝ)) *
            Real.exp (H + (((n - 1 : ℕ) : ℝ) * H - ((n - 3 : ℕ) : ℝ) * P))) := by
          dsimp only [E]; rw [← Real.exp_add]
      _ = Real.exp ((n : ℝ) * D + (F * (n : ℝ) +
            (H + (((n - 1 : ℕ) : ℝ) * H - ((n - 3 : ℕ) : ℝ) * P)))) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp ((n : ℝ) * (D + F + H) - ((n - 3 : ℕ) : ℝ) * P) := by rw [hexp_id]
  calc ‖splitDot f 1 a b‖
      ≤ Real.exp ((n : ℝ) * D) *
          (Real.exp (F * (n : ℝ)) * ((n : ℝ) * (Real.exp H * E))) := htot
    _ = (n : ℝ) * (Real.exp ((n : ℝ) * D) *
          (Real.exp (F * (n : ℝ)) * (Real.exp H * E))) := by ring
    _ = (n : ℝ) * Real.exp ((n : ℝ) * (D + F + H) - ((n - 3 : ℕ) : ℝ) * P) := by rw [hexp]

/-! ## The normalized budget -/

/-- Substitution of the normalized budget of `ATG-bridge.tex` §04 `(*)`. With `K = n(D+F+H)` and

`P ≥ K + (n−2)·ln 2 + ln(s/(ε·N·φ(N)))`,

the estimate of `ma18_derivative_bound` gives
`|s|·‖L‖/(n(n−1)φ(N)) ≤ ε·N/((n−1)·2^(n−2))·e^{−(n−4)P}`. -/
theorem ma18_normalized_bound {n : ℕ} (hn : 5 ≤ n) {u : I} (f : (Fin n → I) → ℤ)
    (hsf : ∀ i, f i ≠ 0 → n - 2 ≤ (univ.filter (fun l => i l = u)).card)
    {a a₀ b : I → ℂ} {D F H P : ℝ}
    (hD : (Fintype.card I : ℝ) ≤ Real.exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ Real.exp (F * (n : ℝ)))
    (ha : ∀ j, ‖a j‖ ≤ Real.exp H)
    (hb : ∀ j, ‖b j‖ ≤ Real.exp H)
    (ha₀ : a₀ u = 0)
    (hprox : ∀ j, ‖a j - a₀ j‖ ≤ Real.exp (H - P))
    (hP : 0 ≤ P)
    {s eps N phiN : ℝ} (hs : 0 < s) (heps : 0 < eps) (hN : 0 < N) (hphi : 0 < phiN)
    (hbudget : (n : ℝ) * (D + F + H) + ((n - 2 : ℕ) : ℝ) * Real.log 2 +
      Real.log (s / (eps * N * phiN)) ≤ P) :
    s * ‖splitDot f 1 a b‖ / ((n : ℝ) * ((n : ℝ) - 1) * phiN) ≤
      eps * N / (((n : ℝ) - 1) * (2 : ℝ) ^ (n - 2)) *
        Real.exp (-((n - 4 : ℕ) : ℝ) * P) := by
  have hn3 : 3 ≤ n := by omega
  have hderiv := ma18_derivative_bound hn3 f hsf hD hf ha hb ha₀ hprox hP
  set K := (n : ℝ) * (D + F + H)
  have hpos : 0 < eps * N * phiN := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  -- the budget in exponential form
  have hexpK : Real.exp K ≤ Real.exp P * (eps * N * phiN) / ((2 : ℝ) ^ (n - 2) * s) := by
    have hK : K ≤ P - ((n - 2 : ℕ) : ℝ) * Real.log 2 - Real.log (s / (eps * N * phiN)) := by
      linarith
    have h1 : Real.exp K ≤
        Real.exp (P - ((n - 2 : ℕ) : ℝ) * Real.log 2 - Real.log (s / (eps * N * phiN))) :=
      Real.exp_le_exp.mpr hK
    rw [Real.exp_sub, Real.exp_sub] at h1
    have h2 : Real.exp (((n - 2 : ℕ) : ℝ) * Real.log 2) = (2 : ℝ) ^ (n - 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h3 : Real.exp (Real.log (s / (eps * N * phiN))) = s / (eps * N * phiN) :=
      Real.exp_log (by positivity)
    rw [h2, h3] at h1
    calc Real.exp K ≤ Real.exp P / (2 : ℝ) ^ (n - 2) / (s / (eps * N * phiN)) := h1
      _ = Real.exp P * (eps * N * phiN) / ((2 : ℝ) ^ (n - 2) * s) := by field_simp
  have hexp2 : Real.exp (K - ((n - 3 : ℕ) : ℝ) * P) ≤
      Real.exp P * (eps * N * phiN) / ((2 : ℝ) ^ (n - 2) * s) *
        Real.exp (-((n - 3 : ℕ) : ℝ) * P) := by
    have hsub : K - ((n - 3 : ℕ) : ℝ) * P = K + (-((n - 3 : ℕ) : ℝ) * P) := by ring
    rw [hsub, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hexpK (Real.exp_pos _).le
  have hexp3 : Real.exp P * Real.exp (-((n - 3 : ℕ) : ℝ) * P) =
      Real.exp (-((n - 4 : ℕ) : ℝ) * P) := by
    rw [← Real.exp_add]
    congr 1
    have hn3c : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := Nat.cast_sub (by omega)
    have hn4c : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := Nat.cast_sub (by omega)
    rw [hn3c, hn4c]; ring
  calc s * ‖splitDot f 1 a b‖ / ((n : ℝ) * ((n : ℝ) - 1) * phiN)
      ≤ s * ((n : ℝ) * Real.exp (K - ((n - 3 : ℕ) : ℝ) * P)) /
          ((n : ℝ) * ((n : ℝ) - 1) * phiN) := by
        have : 0 ≤ s / ((n : ℝ) * ((n : ℝ) - 1) * phiN) := by positivity
        gcongr
    _ = s * Real.exp (K - ((n - 3 : ℕ) : ℝ) * P) / (((n : ℝ) - 1) * phiN) := by field_simp
    _ ≤ s * (Real.exp P * (eps * N * phiN) / ((2 : ℝ) ^ (n - 2) * s) *
          Real.exp (-((n - 3 : ℕ) : ℝ) * P)) / (((n : ℝ) - 1) * phiN) := by
        have : 0 ≤ s / (((n : ℝ) - 1) * phiN) := by positivity
        gcongr
    _ = eps * N / (((n : ℝ) - 1) * (2 : ℝ) ^ (n - 2)) *
          (Real.exp P * Real.exp (-((n - 3 : ℕ) : ℝ) * P)) := by
        field_simp
    _ = eps * N / (((n : ℝ) - 1) * (2 : ℝ) ^ (n - 2)) *
          Real.exp (-((n - 4 : ℕ) : ℝ) * P) := by rw [hexp3]

end Estimate

end

/-! ## The conclusion -/

section Conclusion

open Filter
open scoped Topology

/-- The conclusion of `ATG-bridge.tex` §05. Along any family whose normalized budget holds with
`|s| → ∞`, the normalized readout `s·L/(n(n−1)φ(N))` tends to `0`: the budget forces `P → ∞`, and
the bound of `ma18_normalized_bound` then decays like `e^{−(n−4)P}` with `n − 4 ≥ 1`. -/
theorem ma18_nogo_tendsto {n : ℕ} (hn : 5 ≤ n) {eps N phiN K : ℝ}
    (heps : 0 < eps) (hN : 0 < N) (hphi : 0 < phiN)
    (s P L : ℕ → ℝ)
    (hs_pos : ∀ r, 0 < s r)
    (hbudget : ∀ r, K + ((n - 2 : ℕ) : ℝ) * Real.log 2 +
      Real.log (s r / (eps * N * phiN)) ≤ P r)
    (hbound : ∀ r, s r * |L r| / ((n : ℝ) * ((n : ℝ) - 1) * phiN) ≤
      eps * N / (((n : ℝ) - 1) * (2 : ℝ) ^ (n - 2)) *
        Real.exp (-((n - 4 : ℕ) : ℝ) * P r))
    (hs_inf : Tendsto s atTop atTop) :
    Tendsto (fun r => s r * L r / ((n : ℝ) * ((n : ℝ) - 1) * phiN)) atTop (𝓝 0) := by
  have hpos : 0 < eps * N * phiN := by positivity
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn5r : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) * phiN := by
    have : 0 < (n : ℝ) - 1 := by linarith
    positivity
  -- the budget forces P → ∞
  have hPinf : Tendsto P atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hlog : Tendsto (fun r => Real.log (s r)) atTop atTop :=
      Real.tendsto_log_atTop.comp hs_inf
    rw [tendsto_atTop_atTop] at hlog
    obtain ⟨r₀, hr₀⟩ := hlog (b - K - ((n - 2 : ℕ) : ℝ) * Real.log 2 + Real.log (eps * N * phiN))
    refine ⟨r₀, fun r hr => ?_⟩
    have h1 : b - K - ((n - 2 : ℕ) : ℝ) * Real.log 2 + Real.log (eps * N * phiN) ≤
        Real.log (s r) := hr₀ r hr
    have h2 : Real.log (s r / (eps * N * phiN)) =
        Real.log (s r) - Real.log (eps * N * phiN) :=
      Real.log_div (ne_of_gt (hs_pos r)) (ne_of_gt hpos)
    have h3 := hbudget r
    rw [h2] at h3
    linarith
  -- the bound decays
  have hc : 0 < ((n - 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 4)
  have hmul : Tendsto (fun r => ((n - 4 : ℕ) : ℝ) * P r) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr hPinf
  have hneg : Tendsto (fun r => -(((n - 4 : ℕ) : ℝ) * P r)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  have hexp : Tendsto (fun r => Real.exp (-((n - 4 : ℕ) : ℝ) * P r)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun r => -((n - 4 : ℕ) : ℝ) * P r) atTop atBot := by
      have h1 : (fun r => -((n - 4 : ℕ) : ℝ) * P r) =
          (fun r => -(((n - 4 : ℕ) : ℝ) * P r)) := by ext r; ring
      rw [h1]; exact hneg
    simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp h2
  have hdecay : Tendsto (fun r => eps * N / (((n : ℝ) - 1) * (2 : ℝ) ^ (n - 2)) *
      Real.exp (-((n - 4 : ℕ) : ℝ) * P r)) atTop (𝓝 0) := by
    simpa using (hexp.const_mul (eps * N / (((n : ℝ) - 1) * (2 : ℝ) ^ (n - 2))))
  -- squeeze
  have habs : Tendsto (fun r => |s r * L r / ((n : ℝ) * ((n : ℝ) - 1) * phiN)|) atTop (𝓝 0) := by
    refine squeeze_zero (fun r => abs_nonneg _) (fun r => ?_) hdecay
    rw [abs_div, abs_mul, abs_of_pos (hs_pos r), abs_of_pos hden]
    exact hbound r
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using habs

end Conclusion

end MA18NoGo
