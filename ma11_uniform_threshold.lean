import Mathlib

/-!
# MA11: the span-compression threshold is not uniform in the format

This file formalizes the kernel-checkable core of `ATG.md` MA11: the copy-number
threshold of the library's span-compression step (`eventually_compress` in
`OAI/NumberTheory/Transcendence/Tensor/Dual/Symmetric.lean`, used by
`eventually_tp_span` → `eventually_extract` → `far` → `eventually_probe` →
`Multiplicity.assemblyStep`) necessarily grows with the cardinality of the format.

The library statement, at copy number `n`, for an alphabet `I` and a field `K`, is

```text
∀ A : Set ((Fin n → I) → K), (∀ T ∈ A, IsSymmetric T) →
  ∀ U ∈ Submodule.span K A,
    ∃ k T c, bits (Fin k) ≤ ε*n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i
```

where `bits (Fin k) = logb 2 k`.  We prove (`compress_requires_choose_le`) that
this can only hold when

```text
(Fintype.card I).choose n ≤ 2 ^ (ε * n),
```

and (`not_compressHolds_of_small`) that it therefore fails for every
`2 ≤ n ≤ card I / 2` as soon as `ε ≤ 1`.  In particular the threshold of the
library's assembler is at least `card X / 2` for every format `X` of size `≥ 4`
and every price gap `g ≤ 404` (the assembler feeds `ε = g/4/101` into this step).

The proof uses the `C(card I, n)` linearly independent "all letters distinct"
type indicators, whose sum cannot be written with fewer than `C(card I, n)`
members of any family containing them.

Nothing here imports `openai/math`; the definitions are restated so that the
statement is self-contained under the port's pinned toolchain.

Check with (from the `lean/` directory):

```text
lake env lean -R ../research/b1b1-port ../research/b1b1-port/ma11_uniform_threshold.lean
```
-/

namespace B1B1Port.MA11

open Finset

noncomputable section

/-! ## Symmetric tensors and word types -/

/-- Symmetry of a tensor on words of length `n` over the alphabet `I`. This is the
library's `IsSymmetric`. -/
def IsSymmetric {I K : Type*} {n : ℕ} (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w

/-- The set of letters used by a word of length `n`. -/
def wordImage {I : Type} [DecidableEq I] (n : ℕ) (w : Fin n → I) : Finset I :=
  univ.image w

theorem wordImage_comp {I : Type} [DecidableEq I] {n : ℕ} (w : Fin n → I)
    (σ : Equiv.Perm (Fin n)) : wordImage n (w ∘ σ) = wordImage n w := by
  unfold wordImage
  have h : (univ : Finset (Fin n)).image σ = univ := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => ⟨σ.symm x, σ.apply_symm_apply x⟩⟩
  rw [Finset.image_comp, h]

/-- Indicator of the words of length `n` whose image is exactly `S`. -/
def setInd {I : Type} [DecidableEq I] (n : ℕ) (S : Finset I) : (Fin n → I) → ℂ :=
  fun w => if wordImage n w = S then 1 else 0

theorem setInd_symm {I : Type} [DecidableEq I] (n : ℕ) (S : Finset I) :
    IsSymmetric (setInd n S) := by
  intro σ w
  simp only [setInd, wordImage_comp]

/-- A word of length `n` with image exactly `S`, for `S` of size `n`. -/
theorem exists_word_image {I : Type} [DecidableEq I] {n : ℕ} {S : Finset I}
    (hS : S.card = n) : ∃ w : Fin n → I, wordImage n w = S := by
  have hcard : Fintype.card S = n := by simpa using hS
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun j => (e j : I), ?_⟩
  unfold wordImage
  ext x
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact (e j).2
  · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩

/-- The `C(card I, n)` "all letters distinct" type indicators are linearly independent. -/
theorem setInd_linearIndependent (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    LinearIndependent ℂ
      (fun S : ↑(univ.powersetCard n : Finset (Finset I)) => setInd n (S : Finset I)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  have hScard : (S : Finset I).card = n := by
    have := (mem_powersetCard.mp S.2).2
    simpa using this
  obtain ⟨w, hw⟩ := exists_word_image hScard
  have h0 : (∑ T : ↑(univ.powersetCard n : Finset (Finset I)),
      g T • setInd n (T : Finset I)) w = 0 := by
    rw [hg]; rfl
  rw [Finset.sum_apply, Finset.sum_eq_single S] at h0
  · simp only [Pi.smul_apply, setInd, hw, ↓reduceIte, smul_eq_mul, mul_one] at h0
    exact h0
  · intro T _ hTS
    have hne : wordImage n w ≠ (T : Finset I) := by
      rw [hw]; exact fun h => hTS (Subtype.ext h.symm)
    simp [setInd, hne]
  · intro hS; exact absurd (Finset.mem_univ S) hS

/-! ## The span-compression conclusion -/

/-- The conclusion of the library's span-compression step at copy number `n`:
every element of the span of a symmetric family is a combination of at most
`2 ^ (ε * n)` members of that family. -/
def CompressHolds (I : Type) [Fintype I] (n : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Set ((Fin n → I) → ℂ), (∀ T ∈ A, IsSymmetric T) →
    ∀ U ∈ Submodule.span ℂ A,
      ∃ (k : ℕ) (T : Fin k → (Fin n → I) → ℂ) (c : Fin k → ℂ),
        Real.logb 2 (k : ℝ) ≤ ε * n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i

/-- **Threshold obstruction.** If the span-compression conclusion holds at copy number `n`
with rate `ε`, then `C(card I, n) ≤ 2 ^ (ε * n)`. -/
theorem compress_requires_choose_le (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) (ε : ℝ)
    (h : CompressHolds I n ε) :
    (Fintype.card I).choose n ≤ (2 : ℝ) ^ (ε * n) := by
  classical
  let ι := ↑(univ.powersetCard n : Finset (Finset I))
  let A : Set ((Fin n → I) → ℂ) := Set.range (fun S : ι => setInd n (S : Finset I))
  have hsym : ∀ T ∈ A, IsSymmetric T := by
    rintro _ ⟨S, rfl⟩; exact setInd_symm n (S : Finset I)
  let U : (Fin n → I) → ℂ := ∑ S : ι, setInd n (S : Finset I)
  have hU : U ∈ Submodule.span ℂ A :=
    Submodule.sum_mem _ fun S _ => Submodule.subset_span ⟨S, rfl⟩
  obtain ⟨k, T, c, hk, hT, hUeq⟩ := h A hsym U hU
  have hT' : ∀ i, ∃ S : ι, T i = setInd n (S : Finset I) := by
    intro i
    obtain ⟨S, hS⟩ := hT i
    exact ⟨S, hS.symm⟩
  choose φ hφ using hT'
  have hsum : ∑ S : ι, setInd n (S : Finset I) =
      ∑ i : Fin k, c i • setInd n ((φ i : ι) : Finset I) := by
    have hUeq' : ∑ S : ι, setInd n (S : Finset I) = ∑ i : Fin k, c i • T i := hUeq
    rw [hUeq']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφ i]
  have hfib : ∑ S : ι, ∑ i ∈ univ.filter (fun i => φ i = S), c i • setInd n (S : Finset I) =
      ∑ i : Fin k, c i • setInd n ((φ i : ι) : Finset I) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset ι))
      (fun i _ => mem_univ (φ i)) (f := fun i => c i • setInd n ((φ i : ι) : Finset I))]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  let g : ι → ℂ := fun S => 1 - ∑ i ∈ univ.filter (fun i => φ i = S), c i
  have hgin : ∑ S : ι, g S • setInd n (S : Finset I) = 0 := by
    have hsplit : ∑ S : ι, g S • setInd n (S : Finset I) =
        (∑ S : ι, setInd n (S : Finset I)) -
          ∑ S : ι, ∑ i ∈ univ.filter (fun i => φ i = S), c i • setInd n (S : Finset I) := by
      simp only [g, sub_smul, one_smul, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      exact Finset.sum_smul
    rw [hsplit, hsum, hfib, sub_self]
  have hlin := setInd_linearIndependent I n
  rw [Fintype.linearIndependent_iff] at hlin
  have hg0 := hlin g hgin
  have hsurj : Function.Surjective φ := by
    intro S
    have h1 : (1 : ℂ) - ∑ i ∈ univ.filter (fun i => φ i = S), c i = 0 := hg0 S
    have hne : (univ.filter (fun i : Fin k => φ i = S)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty, sub_zero] at h1
      norm_num at h1
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, (mem_filter.mp hi).2⟩
  have hcard : Fintype.card ι ≤ Fintype.card (Fin k) := Fintype.card_le_of_surjective φ hsurj
  have hcardι : Fintype.card ι = (Fintype.card I).choose n := by
    simp [ι]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have h0 : Fintype.card ι = 0 := by simpa using hcard
    rw [hcardι] at h0
    rw [h0]
    positivity
  · have hkle : (k : ℝ) ≤ (2 : ℝ) ^ (ε * n) :=
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hkpos)).mp hk
    have hnat : (Fintype.card I).choose n ≤ k := by
      rw [← hcardι]; simpa using hcard
    exact le_trans (by exact_mod_cast hnat) hkle

/-! ## The Archimedean budget of the character bridge -/

/-- **The character budget is unmeetable at every `n ≥ 4`.**  This is the arithmetic core of
MA11 §4.  For the sign-normalized character bridge (`splitDot f 1 a b = n(n-1)·φ(N)·T^×`)
the framework's `norm_splitDot_step` at the Archimedean place, together with the necessary
condition on `P` coming from the vanishing family, forces

```text
n · (log (φ(N)+1) + 4)  ≤  log ε + log N + log (n(n-1)) + log φ(N)
```

whenever the framework's estimate is to deliver `|T^×| ≤ ε·N`.  Here `φ(N)² ≥ N/2` is the
elementary divisor bound.  The displayed inequality is impossible for `n ≥ 4` and `ε ≤ 1`,
for every `N ≥ 1`; so the framework's estimate is weaker than the trivial bound at every
copy number the assembler can use (`n ≥ 5`, MA5 §2). -/
theorem budget_absurd {n : ℕ} {Φ N ε : ℝ}
    (hn : 4 ≤ n) (hΦ1 : 1 ≤ Φ) (hΦN : Φ ≤ N) (hN1 : 1 ≤ N) (hΦ2 : N ≤ 2 * Φ ^ 2)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (n : ℝ) * (Real.log (Φ + 1) + 4) ≤
      Real.log ε + Real.log N + Real.log ((n : ℝ) * ((n : ℝ) - 1)) + Real.log Φ) : False := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlogΦ0 : 0 ≤ Real.log Φ := Real.log_nonneg hΦ1
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogΦN : Real.log Φ ≤ Real.log N := Real.log_le_log (by linarith) hΦN
  have hlogN : Real.log N ≤ Real.log 2 + 2 * Real.log Φ := by
    have h1 : Real.log N ≤ Real.log (2 * Φ ^ 2) := Real.log_le_log (by linarith) hΦ2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogΦ1 : Real.log Φ ≤ Real.log (Φ + 1) := Real.log_le_log (by linarith) (by linarith)
  have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  have hlognn : Real.log ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 * (n : ℝ) := by
    have h1 : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hnn0
    have h2 : Real.log ((n : ℝ) * ((n : ℝ) - 1)) ≤ Real.log ((n : ℝ) * (n : ℝ)) :=
      Real.log_le_log (by nlinarith) h1
    have h3 : Real.log ((n : ℝ) * (n : ℝ)) = 2 * Real.log (n : ℝ) := by
      rw [Real.log_mul (by linarith) (by linarith)]; ring
    have h4 : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self hnn0
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hL : (n : ℝ) * (Real.log Φ + 4) ≤ (n : ℝ) * (Real.log (Φ + 1) + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hnn0
  have hA : (n : ℝ) * (Real.log Φ + 4) ≤
      Real.log ε + Real.log N + Real.log ((n : ℝ) * ((n : ℝ) - 1)) + Real.log Φ :=
    le_trans hL h
  have hB : (n : ℝ) * Real.log Φ + 4 * (n : ℝ) ≤
      Real.log N + 2 * (n : ℝ) + Real.log Φ := by
    have : (n : ℝ) * (Real.log Φ + 4) = (n : ℝ) * Real.log Φ + 4 * (n : ℝ) := by ring
    linarith
  have hC : ((n : ℝ) - 1) * Real.log Φ + 2 * (n : ℝ) ≤ Real.log N := by linarith
  have hD : ((n : ℝ) - 3) * Real.log Φ + 2 * (n : ℝ) ≤ Real.log 2 := by linarith
  have hE : 0 ≤ ((n : ℝ) - 3) * Real.log Φ := mul_nonneg (by linarith) hlogΦ0
  linarith

/-! ## The numeric corollary -/

/-- `C(2n, n) > 2^n` for `n ≥ 2`. -/
theorem two_mul_choose_gt_two_pow {n : ℕ} (hn : 2 ≤ n) : 2 ^ n < (2 * n).choose n := by
  have hv : (2 * n).choose n = ∑ i ∈ range (n + 1), n.choose i * n.choose i := by
    have h1 : (2 * n).choose n = (n + n).choose n := by
      have : 2 * n = n + n := by ring
      rw [this]
    rw [h1, Nat.add_choose_eq]
    have h2 := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => n.choose i * n.choose j) n
    rw [h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Nat.choose_symm hin]
  have hsq : ∑ i ∈ range (n + 1), n.choose i * n.choose i =
      ∑ i ∈ range (n + 1), n.choose i +
        ∑ i ∈ range (n + 1), (n.choose i * n.choose i - n.choose i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpos : 0 < n.choose i := Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hi))
    have : n.choose i ≤ n.choose i * n.choose i := Nat.le_mul_of_pos_left _ hpos
    omega
  have hpos : 0 < ∑ i ∈ range (n + 1), (n.choose i * n.choose i - n.choose i) := by
    refine Finset.sum_pos' (fun i hi => ?_) ⟨1, mem_range.mpr (by omega), ?_⟩
    · have hpos : 0 < n.choose i := Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hi))
      have : n.choose i ≤ n.choose i * n.choose i := Nat.le_mul_of_pos_left _ hpos
      omega
    · have h1 : n.choose 1 = n := Nat.choose_one_right n
      rw [h1]
      refine Nat.sub_pos_of_lt ?_
      have h2 : n * 2 ≤ n * n := Nat.mul_le_mul_left n hn
      omega
  have hsum : ∑ i ∈ range (n + 1), n.choose i = 2 ^ n := Nat.sum_range_choose n
  omega

/-- **The threshold is at least half the format cardinality.** For `ε ≤ 1`, the
span-compression conclusion fails at every copy number `n` with `2 ≤ n ≤ card I / 2`. -/
theorem not_compressHolds_of_small (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) (ε : ℝ)
    (hε1 : ε ≤ 1) (hn : 2 ≤ n) (hc : 2 * n ≤ Fintype.card I) :
    ¬ CompressHolds I n ε := by
  intro h
  have h1 := compress_requires_choose_le I n ε h
  have h2 : (2 * n).choose n ≤ (Fintype.card I).choose n := Nat.choose_le_choose n hc
  have h3 : 2 ^ n < (2 * n).choose n := two_mul_choose_gt_two_pow hn
  have h4 : (2 : ℝ) ^ (ε * n) ≤ (2 : ℝ) ^ (n : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have h5 : ((2 * n).choose n : ℝ) ≤ (2 : ℝ) ^ (ε * n) := by
    have : ((2 * n).choose n : ℝ) ≤ ((Fintype.card I).choose n : ℝ) := by exact_mod_cast h2
    exact le_trans this h1
  have h6 : (2 : ℝ) ^ n < ((2 * n).choose n : ℝ) := by exact_mod_cast h3
  have h7 : (2 : ℝ) ^ (n : ℝ) = (2 : ℝ) ^ n := by norm_cast
  linarith

end

end B1B1Port.MA11
