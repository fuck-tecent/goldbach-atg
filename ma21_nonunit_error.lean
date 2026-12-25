import Mathlib
import ma10_bridge

/-!
# MA21 Item 162, sub-problem A (kernel-checked): the non-unit error is `o(N)`

`PROBLEM-162.md` §4.2 names sub-problem A as the cheapest first deliverable of Item 162
(`pressure-final-assembly`): `|nonUnitTypeII N| = o(N)`, the estimate that transfers
`|unitTypeII N| = o(N)` to `rawTypeII N = o(N)` through the exact decomposition
`rawTypeII N = unitTypeII N + nonUnitTypeII N` (MA10, kernel-checked).

`ma21_sector_obstruction.tex` proves this on paper with the explicit bound
`|R_w(N)| ≤ √(N/3)·(log N)²`.  This file gives a machine-checked proof of the same
statement for the von Mangoldt weights, with the explicit bound

```text
|nonUnitTypeIIAt U N| ≤ (2 / log 2) · √N · (log N)³        (U arbitrary, N ≥ 2)
```

which is `O(√N (log N)³) = o(N)`.  The proof follows the paper's structure (page 2):

* a contributing reflection `s = N − mn` is a prime power `p^j` with `p ∣ N` and
  `N/2 < s < N`, so each prime divisor of `N` occurs at most once
  (`card_nonUnitReflections_le`);
* the inner sum over the factorizations `mn = N − s` is bounded by
  `2·√(N − s)·log(N − s)` (`fiber_sum_le`), using `#m.divisors ≤ 2√m`
  (`card_divisors_le_two_sqrt`) and `Σ_{d ∣ k} Λ(d) = log k`;
* the resulting `√N (log N)³` bound is `o(N)` (`nonUnitTypeII_littleO`).

Consequences for the route (`rawTypeII_littleO_iff_unitTypeII_littleO`): the open
estimate `RawTypeIILittleO` is *equivalent* to the unit-restricted estimate
`|unitTypeII N| = o(N)`, i.e. after this file Item 162 is exactly Problem B.

No estimate for `unitTypeII` is proved, and nothing about prices or the sector calculus is used:
the file imports only `Mathlib` and `ma10_bridge`.
-/

namespace B1B1Port.MA21

open B1B1Port.ATGTypeII
open B1B1Port.MA10

noncomputable section

/-! ## 1. A divisor count of order `√n` -/

/-- The number of divisors of `n` is at most `2·⌊√n⌋`: the divisors above `⌊√n⌋` inject into
those below it through `d ↦ n / d`. -/
lemma card_divisors_le_two_sqrt_nat (n : ℕ) : n.divisors.card ≤ 2 * Nat.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.divisors_zero]
  · set s := n.divisors.filter (fun d => d ≤ Nat.sqrt n)
    set t := n.divisors.filter (fun d => ¬ d ≤ Nat.sqrt n)
    have hsplit : n.divisors.card = s.card + t.card :=
      (Finset.card_filter_add_card_filter_not (fun d => d ≤ Nat.sqrt n)).symm
    have ht : t.card ≤ s.card := by
      refine Finset.card_le_card_of_injOn (fun d => n / d) ?_ ?_
      · intro d hd
        simp only [t, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨⟨hdvd, -⟩, hlt⟩ := hd
        simp only [s, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hn.ne'⟩, ?_⟩
        rcases Nat.le_sqrt_of_eq_mul (Nat.mul_div_cancel' hdvd).symm with h | h
        · exact absurd h hlt
        · exact h
      · intro d₁ hd₁ d₂ hd₂ h
        simp only [t, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
        change n / d₁ = n / d₂ at h
        have h1 : d₁ * (n / d₁) = d₂ * (n / d₂) := by
          rw [Nat.mul_div_cancel' hd₁.1.1, Nat.mul_div_cancel' hd₂.1.1]
        rw [← h] at h1
        have he : n / d₁ ≠ 0 := by
          intro h0
          have : n = 0 := by
            have := Nat.mul_div_cancel' hd₁.1.1
            rw [h0, mul_zero] at this
            exact this.symm
          exact hn.ne' this
        exact mul_right_cancel₀ he h1
    have hs : s.card ≤ Nat.sqrt n := by
      calc s.card ≤ (Finset.Icc 1 (Nat.sqrt n)).card := by
            refine Finset.card_le_card fun d hd => ?_
            simp only [s, Finset.mem_filter, Nat.mem_divisors] at hd
            exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1.1 hn, hd.2⟩
        _ = Nat.sqrt n := by simp
    omega

/-- The real-valued form: `#n.divisors ≤ 2·√n`. -/
lemma card_divisors_le_two_sqrt (n : ℕ) : (n.divisors.card : ℝ) ≤ 2 * Real.sqrt n := by
  have h1 : (n.divisors.card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
    exact_mod_cast card_divisors_le_two_sqrt_nat n
  have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    have hsq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
    have hnn : (0 : ℝ) ≤ (Nat.sqrt n : ℝ) := Nat.cast_nonneg _
    exact Real.le_sqrt_of_sq_le hsq
  linarith

/-! ## 2. The truncated Möbius weight is `O(√m)` -/

/-- `|a_U(m)| ≤ 2·√m`: the truncated Möbius sum has at most `#m.divisors` terms, each of
absolute value at most `1`. -/
lemma abs_truncatedMoebius_le_two_sqrt (U m : ℕ) :
    |truncatedMoebius U m| ≤ 2 * Real.sqrt m := by
  unfold truncatedMoebius
  calc
    |∑ d ∈ m.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d : ℝ)|
        ≤ ∑ d ∈ m.divisors.filter (fun d => U < d),
            |(ArithmeticFunction.moebius d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ m.divisors.filter (fun d => U < d), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      have hμ : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 :=
        ArithmeticFunction.abs_moebius_le_one
      have hμR : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast hμ
      simpa using hμR
    _ = ((m.divisors.filter (fun d => U < d)).card : ℝ) := by simp
    _ ≤ (m.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    _ ≤ 2 * Real.sqrt m := card_divisors_le_two_sqrt m

/-! ## 3. The reflections that can contribute to `R_N` -/

/-- The reflections `s = N − mn` that can contribute to `R_N`: `N/2 < s < N`, `s` not coprime
to `N`, and `Λ(s) ≠ 0`. -/
def nonUnitReflections (N : ℕ) : Finset ℕ :=
  (reflectedRange N).filter
    (fun s => ¬ s.Coprime N ∧ ArithmeticFunction.vonMangoldt s ≠ 0)

lemma exists_prime_pow_of_vonMangoldt_ne_zero {s : ℕ}
    (hs : ArithmeticFunction.vonMangoldt s ≠ 0) :
    ∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ p ^ k = s :=
  (isPrimePow_nat_iff s).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hs)

/-- A contributing reflection is a prime power `p^k` whose prime divides `N`. -/
lemma prime_dvd_of_mem_nonUnitReflections {N s : ℕ} (hs : s ∈ nonUnitReflections N)
    {p k : ℕ} (hp : Nat.Prime p) (hpk : p ^ k = s) : p ∣ N := by
  simp only [nonUnitReflections, Finset.mem_filter, mem_reflectedRange_iff] at hs
  by_contra hnd
  have hc : p.Coprime N := hp.coprime_iff_not_dvd.mpr hnd
  have hcs : s.Coprime N := by
    rw [← hpk]
    exact hc.pow_left k
  exact hs.2.1 hcs

/-- Each prime divisor of `N` produces at most one contributing reflection: two distinct powers
of one prime differ by a factor of at least `2`, and both lie in `(N/2, N)`. -/
lemma card_nonUnitReflections_le_primeFactors (N : ℕ) :
    (nonUnitReflections N).card ≤ N.primeFactors.card := by
  classical
  let f : ℕ → ℕ := fun s =>
    if h : ArithmeticFunction.vonMangoldt s ≠ 0 then
      Classical.choose (exists_prime_pow_of_vonMangoldt_ne_zero h) else 0
  have hf : ∀ s (h : ArithmeticFunction.vonMangoldt s ≠ 0),
      ∃ k, Nat.Prime (f s) ∧ 0 < k ∧ f s ^ k = s := by
    intro s h
    simp only [f, dite_eq_left h]
    obtain ⟨k, hp, hk, hpk⟩ := Classical.choose_spec (exists_prime_pow_of_vonMangoldt_ne_zero h)
    exact ⟨k, hp, hk, hpk⟩
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro s hs
    simp only [nonUnitReflections, Finset.mem_coe, Finset.mem_filter, mem_reflectedRange_iff] at hs
    obtain ⟨⟨hsHalf, hsLtN⟩, hnotcop, hΛ⟩ := hs
    obtain ⟨k, hp, hk, hpk⟩ := hf s hΛ
    have hdvd : f s ∣ N := by
      refine prime_dvd_of_mem_nonUnitReflections ?_ hp hpk
      simp only [nonUnitReflections, Finset.mem_filter, mem_reflectedRange_iff]
      exact ⟨⟨hsHalf, hsLtN⟩, hnotcop, hΛ⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
  · intro s₁ hs₁ s₂ hs₂ h
    simp only [nonUnitReflections, Finset.mem_coe, Finset.mem_filter, mem_reflectedRange_iff] at hs₁ hs₂
    obtain ⟨⟨h1a, h1b⟩, -, hΛ1⟩ := hs₁
    obtain ⟨⟨h2a, h2b⟩, -, hΛ2⟩ := hs₂
    obtain ⟨k₁, hp₁, hk₁, hpk₁⟩ := hf s₁ hΛ1
    obtain ⟨k₂, hp₂, hk₂, hpk₂⟩ := hf s₂ hΛ2
    set p := f s₁
    have hpk₂' : p ^ k₂ = s₂ := by rw [h]; exact hpk₂
    have hkeq : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exfalso
        have hge : p ^ k₁ * p ≤ p ^ k₂ := by
          calc p ^ k₁ * p = p ^ (k₁ + 1) := by ring
            _ ≤ p ^ k₂ := Nat.pow_le_pow_right hp₁.pos (by omega)
        have h2s : 2 * s₁ ≤ s₂ := by
          calc 2 * s₁ ≤ p * s₁ := Nat.mul_le_mul_right _ hp₁.two_le
            _ = p ^ k₁ * p := by rw [hpk₁]; ring
            _ ≤ p ^ k₂ := hge
            _ = s₂ := hpk₂'
        omega
      · rfl
      · exfalso
        have hge : p ^ k₂ * p ≤ p ^ k₁ := by
          calc p ^ k₂ * p = p ^ (k₂ + 1) := by ring
            _ ≤ p ^ k₁ := Nat.pow_le_pow_right hp₁.pos (by omega)
        have h2s : 2 * s₂ ≤ s₁ := by
          calc 2 * s₂ ≤ p * s₂ := Nat.mul_le_mul_right _ hp₁.two_le
            _ = p ^ k₂ * p := by rw [hpk₂']; ring
            _ ≤ p ^ k₁ := hge
            _ = s₁ := hpk₁
        omega
    rw [← hpk₁, ← hpk₂', hkeq]

/-- `2^{ω(N)} ≤ N`, hence `ω(N) ≤ log N / log 2`. -/
lemma card_primeFactors_le_log_div (N : ℕ) (hN : 0 < N) :
    (N.primeFactors.card : ℝ) ≤ Real.log N / Real.log 2 := by
  have h2 : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p := by
          refine Finset.prod_le_prod fun p hp => ?_
          exact (Nat.mem_primeFactors.mp hp).1.two_le
      _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have h3 : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast h2
  have h4 : (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log N := by
    have hlog := Real.log_le_log (by positivity) h3
    rwa [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (le_div_iff₀ hlog2).mpr (by linarith)

/-- The number of contributing reflections is at most `log N / log 2`. -/
lemma card_nonUnitReflections_le (N : ℕ) (hN : 2 ≤ N) :
    ((nonUnitReflections N).card : ℝ) ≤ Real.log N / Real.log 2 := by
  calc ((nonUnitReflections N).card : ℝ) ≤ (N.primeFactors.card : ℝ) := by
        exact_mod_cast card_nonUnitReflections_le_primeFactors N
    _ ≤ Real.log N / Real.log 2 := card_primeFactors_le_log_div N (by omega)

/-! ## 4. The inner sum over the factorizations of `N − s` -/

/-- For `s` in the reflected range, the sum over the Type-II pairs `(m, n)` with `N − mn = s`
of `|a_U(m)|·Λ(n)·Λ(s)` is at most `Λ(s)·2√(N − s)·log(N − s)`.

The proof is the paper's inequality (1) with `#m.divisors ≤ 2√m` in place of the sharp
`2^{ω(m)−1}` and `Σ_{d ∣ k} Λ(d) = log k`. -/
lemma fiber_sum_le (U N s : ℕ) (hs : s ∈ reflectedRange N) :
    (∑ p ∈ typeIIPairs U N with N - p.1 * p.2 = s,
      |truncatedMoebius U p.1| * ArithmeticFunction.vonMangoldt p.2 *
        ArithmeticFunction.vonMangoldt s) ≤
      ArithmeticFunction.vonMangoldt s * (2 * Real.sqrt ((N - s : ℕ) : ℝ)) *
        Real.log ((N - s : ℕ) : ℝ) := by
  set F := (typeIIPairs U N).filter (fun p => N - p.1 * p.2 = s)
  have hsN : s < N := (mem_reflectedRange_iff.mp hs).2
  have hterm : ∀ p ∈ F,
      |truncatedMoebius U p.1| * ArithmeticFunction.vonMangoldt p.2 *
        ArithmeticFunction.vonMangoldt s ≤
      (2 * Real.sqrt ((N - s : ℕ) : ℝ)) * ArithmeticFunction.vonMangoldt p.2 *
        ArithmeticFunction.vonMangoldt s := by
    intro p hp
    simp only [F, Finset.mem_filter, mem_typeIIPairs_iff] at hp
    obtain ⟨⟨hU1, hU2, hlt⟩, hmul⟩ := hp
    have hp1 : p.1 ≤ N - s := by
      have hpos : 1 ≤ p.2 := by omega
      calc p.1 ≤ p.1 * p.2 := Nat.le_mul_of_pos_right p.1 (by omega)
        _ = N - s := by omega
    have habs : |truncatedMoebius U p.1| ≤ 2 * Real.sqrt ((N - s : ℕ) : ℝ) := by
      calc |truncatedMoebius U p.1| ≤ 2 * Real.sqrt p.1 := abs_truncatedMoebius_le_two_sqrt U p.1
        _ ≤ 2 * Real.sqrt ((N - s : ℕ) : ℝ) := by
            have hsq : Real.sqrt (p.1 : ℝ) ≤ Real.sqrt ((N - s : ℕ) : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast hp1)
            linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right habs ArithmeticFunction.vonMangoldt_nonneg)
      ArithmeticFunction.vonMangoldt_nonneg
  have hinj : Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) := by
    intro p hp q hq h
    simp only [F, Finset.mem_coe, Finset.mem_filter, mem_typeIIPairs_iff] at hp hq
    have h1 : p.1 * p.2 = N - s := by omega
    have h2 : q.1 * q.2 = N - s := by omega
    have hp2 : p.2 ≠ 0 := by omega
    rw [← h] at h2
    exact Prod.ext (mul_right_cancel₀ hp2 (h1.trans h2.symm)) h
  have himg : F.image Prod.snd ⊆ (N - s).divisors := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    simp only [F, Finset.mem_filter, mem_typeIIPairs_iff] at hp
    obtain ⟨⟨-, -, hlt⟩, hmul⟩ := hp
    have hmul' : p.1 * p.2 = N - s := by omega
    refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
    have hdvd : p.2 ∣ p.1 * p.2 := Nat.dvd_mul_left p.2 p.1
    rwa [hmul'] at hdvd
  have hsum : (∑ p ∈ F, ArithmeticFunction.vonMangoldt p.2) ≤ Real.log ((N - s : ℕ) : ℝ) := by
    calc (∑ p ∈ F, ArithmeticFunction.vonMangoldt p.2)
        = ∑ n ∈ F.image Prod.snd, ArithmeticFunction.vonMangoldt n := by
            rw [Finset.sum_image hinj]
      _ ≤ ∑ n ∈ (N - s).divisors, ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ =>
              ArithmeticFunction.vonMangoldt_nonneg)
      _ = Real.log ((N - s : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
  calc (∑ p ∈ F, |truncatedMoebius U p.1| * ArithmeticFunction.vonMangoldt p.2 *
          ArithmeticFunction.vonMangoldt s)
      ≤ ∑ p ∈ F, (2 * Real.sqrt ((N - s : ℕ) : ℝ)) * ArithmeticFunction.vonMangoldt p.2 *
          ArithmeticFunction.vonMangoldt s := Finset.sum_le_sum hterm
    _ = (2 * Real.sqrt ((N - s : ℕ) : ℝ)) * ArithmeticFunction.vonMangoldt s *
          ∑ p ∈ F, ArithmeticFunction.vonMangoldt p.2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ (2 * Real.sqrt ((N - s : ℕ) : ℝ)) * ArithmeticFunction.vonMangoldt s *
          Real.log ((N - s : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left hsum ?_
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
          ArithmeticFunction.vonMangoldt_nonneg
    _ = ArithmeticFunction.vonMangoldt s * (2 * Real.sqrt ((N - s : ℕ) : ℝ)) *
          Real.log ((N - s : ℕ) : ℝ) := by ring

/-! ## 5. The main bound -/

/-- **Sub-problem A, explicit form.**  For every cutoff `U` and every `N ≥ 2`,
`|nonUnitTypeIIAt U N| ≤ (2 / log 2)·√N·(log N)³`. -/
theorem abs_nonUnitTypeIIAt_le (U N : ℕ) (hN : 2 ≤ N) :
    |nonUnitTypeIIAt U N| ≤ (2 / Real.log 2) * Real.sqrt N * (Real.log N) ^ 3 := by
  set R := reflectedRange N
  have hA : |nonUnitTypeIIAt U N| ≤
      ∑ p ∈ typeIIPairs U N, if (N - p.1 * p.2).Coprime N then 0 else
        |truncatedMoebius U p.1| * ArithmeticFunction.vonMangoldt p.2 *
          ArithmeticFunction.vonMangoldt (N - p.1 * p.2) := by
    unfold nonUnitTypeIIAt
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    split_ifs with h
    · simp
    · rw [abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hmaps : ∀ p ∈ typeIIPairs U N, N - p.1 * p.2 ∈ R := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_typeIIPairs_iff.mp hp
    have hpos : 1 ≤ p.1 * p.2 := Nat.mul_pos (by omega) (by omega)
    rw [mem_reflectedRange_iff]
    omega
  have hB : (∑ p ∈ typeIIPairs U N, if (N - p.1 * p.2).Coprime N then 0 else
        |truncatedMoebius U p.1| * ArithmeticFunction.vonMangoldt p.2 *
          ArithmeticFunction.vonMangoldt (N - p.1 * p.2)) =
      ∑ s ∈ R, ∑ p ∈ typeIIPairs U N with N - p.1 * p.2 = s,
        if s.Coprime N then 0 else
          |truncatedMoebius U p.1| * ArithmeticFunction.vonMangoldt p.2 *
            ArithmeticFunction.vonMangoldt s := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := typeIIPairs U N) (t := R)
      (g := fun p => N - p.1 * p.2) hmaps
      (fun p => if (N - p.1 * p.2).Coprime N then 0 else
        |truncatedMoebius U p.1| * ArithmeticFunction.vonMangoldt p.2 *
          ArithmeticFunction.vonMangoldt (N - p.1 * p.2))
    rw [← hfib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  have hC : ∀ s ∈ R,
      (∑ p ∈ typeIIPairs U N with N - p.1 * p.2 = s,
        if s.Coprime N then 0 else
          |truncatedMoebius U p.1| * ArithmeticFunction.vonMangoldt p.2 *
            ArithmeticFunction.vonMangoldt s) ≤
      if s.Coprime N then 0 else
        ArithmeticFunction.vonMangoldt s * (2 * Real.sqrt ((N - s : ℕ) : ℝ)) *
          Real.log ((N - s : ℕ) : ℝ) := by
    intro s hs
    by_cases hcop : s.Coprime N
    · have hsum0 : (∑ p ∈ typeIIPairs U N with N - p.1 * p.2 = s,
          if s.Coprime N then 0 else
            |truncatedMoebius U p.1| * ArithmeticFunction.vonMangoldt p.2 *
              ArithmeticFunction.vonMangoldt s) = 0 := by simp [hcop]
      have hrhs : (if s.Coprime N then (0 : ℝ) else
          ArithmeticFunction.vonMangoldt s * (2 * Real.sqrt ((N - s : ℕ) : ℝ)) *
            Real.log ((N - s : ℕ) : ℝ)) = 0 := by simp [hcop]
      linarith
    · have hsum : (∑ p ∈ typeIIPairs U N with N - p.1 * p.2 = s,
          if s.Coprime N then 0 else
            |truncatedMoebius U p.1| * ArithmeticFunction.vonMangoldt p.2 *
              ArithmeticFunction.vonMangoldt s) =
          ∑ p ∈ typeIIPairs U N with N - p.1 * p.2 = s,
            |truncatedMoebius U p.1| * ArithmeticFunction.vonMangoldt p.2 *
              ArithmeticFunction.vonMangoldt s := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [hcop]
      have hrhs : (if s.Coprime N then (0 : ℝ) else
          ArithmeticFunction.vonMangoldt s * (2 * Real.sqrt ((N - s : ℕ) : ℝ)) *
            Real.log ((N - s : ℕ) : ℝ)) =
          ArithmeticFunction.vonMangoldt s * (2 * Real.sqrt ((N - s : ℕ) : ℝ)) *
            Real.log ((N - s : ℕ) : ℝ) := by simp [hcop]
      rw [hsum, hrhs]
      exact fiber_sum_le U N s hs
  have hD : (∑ s ∈ R, if s.Coprime N then 0 else
        ArithmeticFunction.vonMangoldt s * (2 * Real.sqrt ((N - s : ℕ) : ℝ)) *
          Real.log ((N - s : ℕ) : ℝ)) =
      ∑ s ∈ nonUnitReflections N,
        ArithmeticFunction.vonMangoldt s * (2 * Real.sqrt ((N - s : ℕ) : ℝ)) *
          Real.log ((N - s : ℕ) : ℝ) := by
    unfold nonUnitReflections
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : s.Coprime N
    · simp [h1]
    · by_cases h2 : ArithmeticFunction.vonMangoldt s = 0
      · simp [h1, h2]
      · simp [h1, h2]
  have hE : (∑ s ∈ nonUnitReflections N,
        ArithmeticFunction.vonMangoldt s * (2 * Real.sqrt ((N - s : ℕ) : ℝ)) *
          Real.log ((N - s : ℕ) : ℝ)) ≤
      ((nonUnitReflections N).card : ℝ) * (2 * Real.sqrt N * (Real.log N) ^ 2) := by
    have hterm : ∀ s ∈ nonUnitReflections N,
        ArithmeticFunction.vonMangoldt s * (2 * Real.sqrt ((N - s : ℕ) : ℝ)) *
          Real.log ((N - s : ℕ) : ℝ) ≤ 2 * Real.sqrt N * (Real.log N) ^ 2 := by
      intro s hs
      simp only [nonUnitReflections, Finset.mem_filter, mem_reflectedRange_iff] at hs
      obtain ⟨⟨hhalf, hsLtN⟩, -, -⟩ := hs
      have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hsN : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsLtN.le
      have hNs : (1 : ℝ) ≤ ((N - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - s)
      have hNsN : ((N - s : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N s
      have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have hΛ : ArithmeticFunction.vonMangoldt s ≤ Real.log N :=
        ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hspos hsN)
      have hsqrt : 2 * Real.sqrt ((N - s : ℕ) : ℝ) ≤ 2 * Real.sqrt N := by
        have := Real.sqrt_le_sqrt hNsN
        linarith
      have hlog : Real.log ((N - s : ℕ) : ℝ) ≤ Real.log N :=
        Real.log_le_log (by linarith) hNsN
      have h1 : ArithmeticFunction.vonMangoldt s * (2 * Real.sqrt ((N - s : ℕ) : ℝ)) ≤
          Real.log N * (2 * Real.sqrt N) :=
        mul_le_mul hΛ hsqrt (by positivity) (by positivity)
      have h2 := mul_le_mul h1 hlog (Real.log_nonneg hNs) (by positivity)
      linarith [show Real.log N * (2 * Real.sqrt N) * Real.log N =
        2 * Real.sqrt N * (Real.log N) ^ 2 by ring]
    calc (∑ s ∈ nonUnitReflections N,
            ArithmeticFunction.vonMangoldt s * (2 * Real.sqrt ((N - s : ℕ) : ℝ)) *
              Real.log ((N - s : ℕ) : ℝ))
        ≤ ∑ _s ∈ nonUnitReflections N, (2 * Real.sqrt N * (Real.log N) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = ((nonUnitReflections N).card : ℝ) * (2 * Real.sqrt N * (Real.log N) ^ 2) := by simp
  calc |nonUnitTypeIIAt U N|
      ≤ ∑ p ∈ typeIIPairs U N, if (N - p.1 * p.2).Coprime N then 0 else
          |truncatedMoebius U p.1| * ArithmeticFunction.vonMangoldt p.2 *
            ArithmeticFunction.vonMangoldt (N - p.1 * p.2) := hA
    _ = ∑ s ∈ R, ∑ p ∈ typeIIPairs U N with N - p.1 * p.2 = s,
          if s.Coprime N then 0 else
            |truncatedMoebius U p.1| * ArithmeticFunction.vonMangoldt p.2 *
              ArithmeticFunction.vonMangoldt s := hB
    _ ≤ ∑ s ∈ R, if s.Coprime N then 0 else
          ArithmeticFunction.vonMangoldt s * (2 * Real.sqrt ((N - s : ℕ) : ℝ)) *
            Real.log ((N - s : ℕ) : ℝ) := Finset.sum_le_sum hC
    _ = ∑ s ∈ nonUnitReflections N,
          ArithmeticFunction.vonMangoldt s * (2 * Real.sqrt ((N - s : ℕ) : ℝ)) *
            Real.log ((N - s : ℕ) : ℝ) := hD
    _ ≤ ((nonUnitReflections N).card : ℝ) * (2 * Real.sqrt N * (Real.log N) ^ 2) := hE
    _ ≤ (Real.log N / Real.log 2) * (2 * Real.sqrt N * (Real.log N) ^ 2) := by
        refine mul_le_mul_of_nonneg_right (card_nonUnitReflections_le N hN) ?_
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg N)) (sq_nonneg _)
    _ = (2 / Real.log 2) * Real.sqrt N * (Real.log N) ^ 3 := by ring

/-! ## 6. Sub-problem A: `|nonUnitTypeII N| = o(N)` -/

/-- `log x ≤ 12·x^{1/12}` for `x > 0`. -/
lemma log_le_twelve_rpow (x : ℝ) (hx : 0 < x) : Real.log x ≤ 12 * x ^ (1 / 12 : ℝ) := by
  have hy : 0 < x ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ (1 / 12 : ℝ)) ≤ x ^ (1 / 12 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hy
  have h2 : Real.log (x ^ (1 / 12 : ℝ)) = (1 / 12 : ℝ) * Real.log x := Real.log_rpow hx _
  have h3 : (1 / 12 : ℝ) * Real.log x ≤ x ^ (1 / 12 : ℝ) := by linarith
  linarith

/-- **Sub-problem A with an explicit threshold.**  For every `ε > 0` and every
`N ≥ max 2 ⌈(3456 / (log 2 · ε))⁴⌉`, `|nonUnitTypeII N| ≤ ε·N`. -/
theorem abs_nonUnitTypeII_le_of_ge (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (hN : max 2 ⌈(3456 / Real.log 2 / ε) ^ 4⌉₊ ≤ N) :
    |nonUnitTypeII N| ≤ ε * (N : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := 3456 / Real.log 2
  have hK : 0 < K := div_pos (by norm_num) hlog2
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge : (K / ε) ^ 4 ≤ (N : ℝ) := by
    have h1 : (K / ε) ^ 4 ≤ (⌈(K / ε) ^ 4⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(K / ε) ^ 4⌉₊ : ℝ) ≤ (N : ℝ) := by
      have : ⌈(K / ε) ^ 4⌉₊ ≤ N := le_trans (le_max_right _ _) hN
      exact_mod_cast this
    linarith
  have hquarter : K / ε ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h0 : (0 : ℝ) ≤ (K / ε) ^ 4 := by positivity
    have hstep := Real.rpow_le_rpow h0 hNge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hlhs : ((K / ε) ^ 4) ^ (1 / 4 : ℝ) = K / ε := by
      rw [← Real.rpow_natCast (K / ε) 4, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
    rwa [hlhs] at hstep
  have hbound : |nonUnitTypeII N| ≤ (2 / Real.log 2) * Real.sqrt N * (Real.log N) ^ 3 :=
    abs_nonUnitTypeIIAt_le (cutU N) N hN2
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogle : Real.log N ≤ 12 * (N : ℝ) ^ (1 / 12 : ℝ) := log_le_twelve_rpow (N : ℝ) hNpos
  have hcube : (Real.log N) ^ 3 ≤ 1728 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (Real.log N) ^ 3 ≤ (12 * (N : ℝ) ^ (1 / 12 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hlogN hlogle 3
    have h2 : (12 * (N : ℝ) ^ (1 / 12 : ℝ)) ^ 3 =
        1728 * ((N : ℝ) ^ (1 / 12 : ℝ)) ^ (3 : ℕ) := by ring
    rw [h2] at h1
    have h3 : ((N : ℝ) ^ (1 / 12 : ℝ)) ^ (3 : ℕ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
        show (1 / 12 : ℝ) * ((3 : ℕ) : ℝ) = 1 / 4 by norm_num]
    rwa [h3] at h1
  have hsqrt : Real.sqrt N * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos,
      show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
  have hN34 : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_add hNpos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  have hKε : K ≤ ε * (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hquarter
  calc |nonUnitTypeII N|
      ≤ (2 / Real.log 2) * Real.sqrt N * (Real.log N) ^ 3 := hbound
    _ ≤ (2 / Real.log 2) * Real.sqrt N * (1728 * (N : ℝ) ^ (1 / 4 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left hcube ?_
        exact mul_nonneg (div_nonneg (by norm_num) hlog2.le) (Real.sqrt_nonneg N)
    _ = K * (N : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← hsqrt]
        unfold K
        ring
    _ ≤ (ε * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hKε (by positivity)
    _ = ε * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) := by ring
    _ = ε * (N : ℝ) := by rw [mul_comm ((N : ℝ) ^ (1 / 4 : ℝ)), hN34]

/-- **Sub-problem A.**  `|nonUnitTypeII N| = o(N)`, with no parity assumption. -/
theorem nonUnitTypeII_littleO :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |nonUnitTypeII N| ≤ ε * (N : ℝ) :=
  fun ε hε => ⟨max 2 ⌈(3456 / Real.log 2 / ε) ^ 4⌉₊, fun N hN => abs_nonUnitTypeII_le_of_ge ε hε N hN⟩

/-! ## 7. Consequence: the open estimate is exactly the unit-restricted estimate -/

/-- The unit-restricted estimate `|T^×(N)| = o(N)` along even `N` — Problem B of
`PROBLEM-B.md`. -/
def UnitTypeIILittleO : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → |unitTypeII N| ≤ ε * (N : ℝ)

/-- With sub-problem A in hand, `RawTypeIILittleO` is equivalent to `UnitTypeIILittleO`:
the Type-II estimate of the ATG programme is exactly the unit-restricted estimate. -/
theorem rawTypeII_littleO_iff_unitTypeII_littleO : RawTypeIILittleO ↔ UnitTypeIILittleO := by
  constructor
  · intro h ε hε
    obtain ⟨N₀, hN₀⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := nonUnitTypeII_littleO (ε / 2) (half_pos hε)
    refine ⟨max N₀ N₁, fun N hN hEven => ?_⟩
    have h1 : |rawTypeII N| ≤ (ε / 2) * (N : ℝ) := hN₀ N (le_trans (le_max_left _ _) hN) hEven
    have h2 : |nonUnitTypeII N| ≤ (ε / 2) * (N : ℝ) := hN₁ N (le_trans (le_max_right _ _) hN)
    have h3 : unitTypeII N = rawTypeII N - nonUnitTypeII N := by
      linarith [rawTypeII_eq_unit_add_nonUnit N]
    have h4 : |unitTypeII N| ≤ |rawTypeII N| + |nonUnitTypeII N| := by
      rw [h3]; exact abs_sub _ _
    have h5 : (ε / 2) * (N : ℝ) + (ε / 2) * (N : ℝ) = ε * (N : ℝ) := by ring
    linarith
  · intro h ε hε
    obtain ⟨N₀, hN₀⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := nonUnitTypeII_littleO (ε / 2) (half_pos hε)
    refine ⟨max N₀ N₁, fun N hN hEven => ?_⟩
    have h1 : |unitTypeII N| ≤ (ε / 2) * (N : ℝ) := hN₀ N (le_trans (le_max_left _ _) hN) hEven
    have h2 : |nonUnitTypeII N| ≤ (ε / 2) * (N : ℝ) := hN₁ N (le_trans (le_max_right _ _) hN)
    rw [rawTypeII_eq_unit_add_nonUnit]
    have h4 := abs_add_le (unitTypeII N) (nonUnitTypeII N)
    have h5 : (ε / 2) * (N : ℝ) + (ε / 2) * (N : ℝ) = ε * (N : ℝ) := by ring
    linarith

end

end B1B1Port.MA21

#print axioms B1B1Port.MA21.card_divisors_le_two_sqrt
#print axioms B1B1Port.MA21.abs_truncatedMoebius_le_two_sqrt
#print axioms B1B1Port.MA21.card_nonUnitReflections_le
#print axioms B1B1Port.MA21.fiber_sum_le
#print axioms B1B1Port.MA21.abs_nonUnitTypeIIAt_le
#print axioms B1B1Port.MA21.abs_nonUnitTypeII_le_of_ge
#print axioms B1B1Port.MA21.nonUnitTypeII_littleO
#print axioms B1B1Port.MA21.rawTypeII_littleO_iff_unitTypeII_littleO
