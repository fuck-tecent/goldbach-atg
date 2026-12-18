import Mathlib
import atg_type_ii
import ma4_root_degree

/-!
# MA10: the sign-normalized character bilinear bridge identity

This file proves the exact bridge identity recorded as `bilinear-bridge` in `ATG.json`
(`ATG.md` MA1 §5, corrected in MA8 §1):

* the algebraic part — for the probe `f` supported on the tuples with exactly two equal
  character coordinates and units elsewhere, with `f = χ(-1)` on the class of `χ`,
  `splitDot f 1 a b = 2·C(n,2)·Σ_χ χ(-1)·a(χ)·b(χ) = n(n-1)·Σ_χ χ(-1)·a(χ)·b(χ)`;
* the arithmetic part — with `a(χ) = D_χ` and `b(χ) = conj P_χ`,
  `Σ_χ χ(-1)·D_χ·conj(P_χ) = φ(N)·T^×(N)`, where `T^×` is the unit-restricted raw
  Type-II sum.

Consequently `splitDot f 1 a b = n(n-1)·φ(N)·T^×(N)` for the prescribed probe.

It also records the exact decomposition `rawTypeII N = T^×(N) + R_N` and the explicit
counterexample `N = 12` showing that MA1 §5's literal `hbridge` (with `rawTypeII N` in place
of `T^×(N)`) is false as an exact identity.

The definitions `splitPower` / `splitDot` are the ones of `ma4_root_degree.lean`
(namespace `B1B1Port.MA4`), and `rawTypeII` / `truncatedMoebius` are the ones of
`atg_type_ii.lean` (namespace `B1B1Port.ATGTypeII`).

Check with (from the `lean/` directory):

```text
lake env lean -R ../research/b1b1-port -o /tmp/opencode/ma10/atg_type_ii.olean ../research/b1b1-port/atg_type_ii.lean
lake env lean -R ../research/b1b1-port -o /tmp/opencode/ma10/ma4_root_degree.olean ../research/b1b1-port/ma4_root_degree.lean
LEAN_PATH=/tmp/opencode/ma10:$LEAN_PATH lake env lean -R ../research/b1b1-port ../research/b1b1-port/ma10_bridge.lean
```
-/

namespace B1B1Port.MA10

open Polynomial
open scoped BigOperators Ring
open B1B1Port.ATGTypeII B1B1Port.MA4

noncomputable section

/-! ## The prescribed two-equal-character support -/

/-- The tuple with the character `χ` on the positions in `s` and the unit index `none`
elsewhere. -/
def signTuple {Ch : Type} {n : ℕ} (χ : Ch) (s : Finset (Fin n)) : Fin n → Option Ch :=
  fun k => if k ∈ s then some χ else none

/-- The prescribed probe of MA1 §5 / MA8 §1: on a tuple with exactly two equal character
coordinates and units elsewhere it is the sign `χ(-1)`, and it is `0` on every other tuple. -/
def signProbe {Ch : Type} [Fintype Ch] (sign : Ch → ℤ) (n : ℕ) (i : Fin n → Option Ch) : ℤ := by
  classical
  exact ∑ χ : Ch, ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
    if i = signTuple χ s then sign χ else 0

lemma signTuple_injective {Ch : Type} {n : ℕ} {χ χ' : Ch} {s s' : Finset (Fin n)}
    (hs : s.Nonempty) (h : signTuple χ s = signTuple χ' s') : χ = χ' ∧ s = s' := by
  classical
  obtain ⟨k, hk⟩ := hs
  have h1 : signTuple χ s k = some χ := by simp [signTuple, hk]
  have hk' : signTuple χ' s' k = some χ := by rw [(congrFun h k).symm, h1]
  have hχ : χ = χ' := by
    by_cases hks' : k ∈ s'
    · have h2 : signTuple χ' s' k = some χ' := by simp [signTuple, hks']
      rw [hk'] at h2
      exact Option.some.inj h2
    · have h2 : signTuple χ' s' k = none := by simp [signTuple, hks']
      rw [hk'] at h2
      exact absurd h2 (by simp)
  refine ⟨hχ, ?_⟩
  ext j
  have hj : signTuple χ s j = signTuple χ' s' j := congrFun h j
  simp only [signTuple] at hj
  by_cases hjs : j ∈ s <;> by_cases hjs' : j ∈ s' <;> simp [hjs, hjs'] at hj ⊢

/-- On a prescribed support tuple the probe is the sign of its character. -/
lemma signProbe_signTuple {Ch : Type} [Fintype Ch] {n : ℕ} (sign : Ch → ℤ) (χ : Ch)
    (s : Finset (Fin n)) (hs : s.card = 2) : signProbe sign n (signTuple χ s) = sign χ := by
  classical
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  unfold signProbe
  rw [Finset.sum_eq_single χ]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts
      have hne' : signTuple χ s ≠ signTuple χ t := by
        intro h
        exact hts (signTuple_injective hne h).2.symm
      simp [hne']
    · intro h
      exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩) h
  · intro χ' _ hχ'
    apply Finset.sum_eq_zero
    intro t _
    have hne' : signTuple χ s ≠ signTuple χ' t := by
      intro h
      exact hχ' (signTuple_injective hne h).1.symm
    simp [hne']
  · intro h
    exact absurd (Finset.mem_univ χ) h

/-- Off the prescribed support the probe vanishes. -/
lemma signProbe_eq_zero_of_not_support {Ch : Type} [Fintype Ch] {n : ℕ} (sign : Ch → ℤ)
    (i : Fin n → Option Ch) (h : ∀ χ s, s.card = 2 → i ≠ signTuple χ s) :
    signProbe sign n i = 0 := by
  classical
  unfold signProbe
  apply Finset.sum_eq_zero
  intro χ _
  apply Finset.sum_eq_zero
  intro s hs
  have hne : i ≠ signTuple χ s := h χ s (Finset.mem_powersetCard.mp hs).2
  simp [hne]

open Classical in
/-- The support of `signProbe` is exactly the set of tuples with exactly two equal character
coordinates and units elsewhere. -/
lemma support_iff {Ch : Type} {n : ℕ} (i : Fin n → Option Ch) :
    (∃ χ : Ch, ∃ s : Finset (Fin n), s.card = 2 ∧ i = signTuple χ s) ↔
      ∃ χ : Ch, (Finset.univ.filter (fun k => i k = some χ)).card = 2 ∧
        ∀ k, i k ≠ some χ → i k = none := by
  constructor
  · rintro ⟨χ, s, hs, rfl⟩
    refine ⟨χ, ?_, ?_⟩
    · have hfilt : (Finset.univ.filter (fun k => signTuple χ s k = some χ)) = s := by
        ext k
        simp [signTuple]
      rw [hfilt, hs]
    · intro k hk
      simp only [signTuple] at hk ⊢
      split_ifs with hks
      · simp [hks] at hk
      · rfl
  · rintro ⟨χ, hcard, hrest⟩
    refine ⟨χ, Finset.univ.filter (fun k => i k = some χ), hcard, ?_⟩
    ext k
    simp only [signTuple, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hk : i k = some χ
    · simp [hk]
    · simp [hrest k hk]

/-! ## The algebraic bridge -/

open Classical in
/-- The prescribed probe paired with a split power is the sum over the support tuples. -/
lemma splitDot_signProbe {Ch R : Type} [Fintype Ch] [CommRing R] {n : ℕ} (sign : Ch → ℤ)
    (j : ℕ) (a b : Option Ch → R) :
    splitDot (signProbe sign n) j a b =
      ∑ χ : Ch, ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        (sign χ : R) * splitPower n j a b (signTuple χ s) := by
  unfold splitDot signProbe
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single (signTuple χ s)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    simp at h

/-- The generating polynomial on a prescribed support tuple factors as
`(a(1) + t·b(1))^(n-2)·(a(χ) + t·b(χ))²` (MA9 §2). -/
lemma prod_signTuple {Ch R : Type} [CommSemiring R] {n : ℕ} (a b : Option Ch → R)
    (χ : Ch) (s : Finset (Fin n)) (hs : s.card = 2) :
    (∏ k : Fin n, (C (a (signTuple χ s k)) + X * C (b (signTuple χ s k)))) =
      (C (a none) + X * C (b none)) ^ (n - 2) * (C (a (some χ)) + X * C (b (some χ))) ^ 2 := by
  classical
  have hsplit : (∏ k : Fin n, (C (a (signTuple χ s k)) + X * C (b (signTuple χ s k)))) =
      (∏ k ∈ s, (C (a (signTuple χ s k)) + X * C (b (signTuple χ s k)))) *
      (∏ k ∈ Finset.univ \ s, (C (a (signTuple χ s k)) + X * C (b (signTuple χ s k)))) :=
    (Finset.prod_sdiff (Finset.subset_univ s)).symm.trans (mul_comm _ _)
  have h1 : (∏ k ∈ s, (C (a (signTuple χ s k)) + X * C (b (signTuple χ s k)))) =
      (C (a (some χ)) + X * C (b (some χ))) ^ 2 := by
    have hc : ∀ k ∈ s, (C (a (signTuple χ s k)) + X * C (b (signTuple χ s k))) =
        (C (a (some χ)) + X * C (b (some χ))) := by
      intro k hk
      simp [signTuple, hk]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, hs]
  have h2 : (∏ k ∈ Finset.univ \ s, (C (a (signTuple χ s k)) + X * C (b (signTuple χ s k)))) =
      (C (a none) + X * C (b none)) ^ (n - 2) := by
    have hc : ∀ k ∈ Finset.univ \ s, (C (a (signTuple χ s k)) + X * C (b (signTuple χ s k))) =
        (C (a none) + X * C (b none)) := by
      intro k hk
      simp [signTuple, (Finset.mem_sdiff.mp hk).2]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_fin, hs]
  rw [hsplit, h1, h2, mul_comm]

/-- On a prescribed support tuple, with `a(1) = 1` and `b(1) = 0`, the first split power is
`2·a(χ)·b(χ)` (MA1 §5, MA8 §1). -/
lemma splitPower_one_signTuple {Ch R : Type} [CommRing R] {n : ℕ} (a b : Option Ch → R)
    (ha : a none = 1) (hb : b none = 0) (χ : Ch) (s : Finset (Fin n)) (hs : s.card = 2) :
    splitPower n 1 a b (signTuple χ s) = 2 * a (some χ) * b (some χ) := by
  unfold splitPower
  rw [prod_signTuple a b χ s hs, ha, hb]
  simp only [map_zero, map_one, mul_zero, add_zero, one_pow, one_mul]
  set α := a (some χ)
  set β := b (some χ)
  have hsq : (C α + X * C β) ^ 2 = C (α ^ 2) + C (2 * α * β) * X + C (β ^ 2) * X ^ 2 := by
    simp only [sq, mul_add, add_mul, C_mul, C_ofNat]
    ring
  rw [hsq, coeff_add, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_C_succ]
  norm_num

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      ring

private lemma two_mul_choose_two_cast (R : Type) [CommRing R] (n : ℕ) :
    2 * (n.choose 2 : R) = (n * (n - 1) : R) := by
  rcases n with _ | m
  · simp
  · have h := two_mul_choose_two (m + 1)
    simp only [Nat.add_sub_cancel] at h
    have hR : ((2 * (m + 1).choose 2 : ℕ) : R) = (((m + 1) * m : ℕ) : R) := by rw [h]
    push_cast at hR
    push_cast
    linear_combination hR

open Classical in
/-- **The algebraic bridge.** For the probe of MA1 §5 / MA8 §1,
`splitDot f 1 a b = 2·C(n,2)·Σ_χ χ(-1)·a(χ)·b(χ) = n(n-1)·Σ_χ χ(-1)·a(χ)·b(χ)`. -/
theorem splitDot_signProbe_one {Ch R : Type} [Fintype Ch] [CommRing R] {n : ℕ} (sign : Ch → ℤ)
    (a b : Option Ch → R) (ha : a none = 1) (hb : b none = 0) :
    splitDot (signProbe sign n) 1 a b =
      (n * (n - 1) : R) * ∑ χ : Ch, (sign χ : R) * a (some χ) * b (some χ) := by
  rw [splitDot_signProbe]
  have hinner : ∀ χ : Ch,
      (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        (sign χ : R) * splitPower n 1 a b (signTuple χ s)) =
      (n.choose 2 : R) * ((sign χ : R) * (2 * a (some χ) * b (some χ))) := by
    intro χ
    have hcongr : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        (sign χ : R) * splitPower n 1 a b (signTuple χ s) =
          (sign χ : R) * (2 * a (some χ) * b (some χ)) := by
      intro s hs
      rw [splitPower_one_signTuple a b ha hb χ s (Finset.mem_powersetCard.mp hs).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
      nsmul_eq_mul]
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  have hsum : (∑ χ : Ch, (sign χ : R) * (2 * a (some χ) * b (some χ))) =
      2 * ∑ χ : Ch, (sign χ : R) * a (some χ) * b (some χ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    ring
  rw [hsum, ← mul_assoc]
  have hchoose : (n.choose 2 : R) * 2 = (n * (n - 1) : R) := by
    rw [mul_comm]
    exact two_mul_choose_two_cast R n
  rw [hchoose]

/-! ## The arithmetic side: `D_χ`, `P_χ` and the unit-restricted Type-II sum -/

/-- The reflected range `N/2 < s < N` (`X = N/2`). -/
def reflectedRange (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun s => N / 2 < s ∧ s < N)

lemma mem_reflectedRange_iff {N s : ℕ} : s ∈ reflectedRange N ↔ N / 2 < s ∧ s < N := by
  simp only [reflectedRange, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h1, h2⟩

/-- The Type-II index pairs `(m, n)` with `U < m`, `U < n` and `2 * m * n < N`. -/
def typeIIPairs (U N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
    (fun p => U < p.1 ∧ U < p.2 ∧ 2 * (p.1 * p.2) < N)

lemma mem_typeIIPairs_iff {U N : ℕ} {p : ℕ × ℕ} :
    p ∈ typeIIPairs U N ↔ U < p.1 ∧ U < p.2 ∧ 2 * (p.1 * p.2) < N := by
  simp only [typeIIPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨h1, h2, h3⟩
    have hle1 : p.1 ≤ p.1 * p.2 := by
      have : 1 ≤ p.2 := by omega
      simpa using Nat.mul_le_mul_left p.1 this
    have hle2 : p.2 ≤ p.1 * p.2 := by
      have : 1 ≤ p.1 := by omega
      simpa using Nat.mul_le_mul_right p.2 this
    exact ⟨⟨by omega, by omega⟩, h1, h2, h3⟩

/-- `D_χ = Σ_{m,n>U, 2mn<N} a_m·Λ(n)·χ(mn)` (MA2 §3, MA8 §1). -/
noncomputable def Dchi (U N : ℕ) (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ p ∈ typeIIPairs U N,
    (truncatedMoebius U p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) *
      χ ((p.1 * p.2 : ℕ) : ZMod N)

/-- `P_χ = Σ_{N/2 < s < N} Λ(s)·χ(s)` (MA2 §3, MA8 §1). -/
noncomputable def Pchi (N : ℕ) (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ s ∈ reflectedRange N, (ArithmeticFunction.vonMangoldt s : ℂ) * χ (s : ZMod N)

/-- `T^×(N)`: the raw Type-II sum restricted to reflected prime powers coprime to `N`. -/
noncomputable def unitTypeIIAt (U N : ℕ) : ℝ :=
  ∑ p ∈ typeIIPairs U N, if (N - p.1 * p.2).Coprime N then
    truncatedMoebius U p.1 * ArithmeticFunction.vonMangoldt p.2 *
      ArithmeticFunction.vonMangoldt (N - p.1 * p.2) else 0

/-- `R_N`: the part of the raw Type-II sum with `N - mn` not coprime to `N`. -/
noncomputable def nonUnitTypeIIAt (U N : ℕ) : ℝ :=
  ∑ p ∈ typeIIPairs U N, if (N - p.1 * p.2).Coprime N then 0 else
    truncatedMoebius U p.1 * ArithmeticFunction.vonMangoldt p.2 *
      ArithmeticFunction.vonMangoldt (N - p.1 * p.2)

/-! ## Character orthogonality -/

private lemma mul_ring_inverse_eq_one_iff {N : ℕ} [Fact (1 < N)] (x s : ZMod N) :
    x * s⁻¹ʳ = 1 ↔ IsUnit s ∧ x = s := by
  constructor
  · intro h
    by_cases hs : IsUnit s
    · refine ⟨hs, ?_⟩
      have h2 : x = x * (s⁻¹ʳ * s) := by rw [Ring.inverse_mul_cancel s hs, mul_one]
      rw [h2, ← mul_assoc, h, one_mul]
    · rw [Ring.inverse_non_unit s hs, mul_zero] at h
      exact absurd h zero_ne_one
  · intro h'
    obtain ⟨hs, hx⟩ := h'
    rw [hx]
    exact Ring.mul_inverse_cancel s hs

/-- The signed character pairing of one `(mn, s)` term. -/
lemma sum_chars_sign_mul (N : ℕ) [Fact (1 < N)] (k s : ℕ) :
    ∑ χ : DirichletCharacter ℂ N, χ (-1) * χ (k : ZMod N) * star (χ (s : ZMod N)) =
      if IsUnit (s : ZMod N) ∧ (s : ZMod N) = -(k : ZMod N) then (N.totient : ℂ) else 0 := by
  have hstar : ∀ χ : DirichletCharacter ℂ N, star (χ (s : ZMod N)) = χ (s : ZMod N)⁻¹ʳ :=
    fun χ => (MulChar.star_apply' χ (s : ZMod N)).trans (MulChar.inv_apply χ (s : ZMod N))
  simp_rw [hstar]
  have hmul : ∀ χ : DirichletCharacter ℂ N,
      χ (-1) * χ (k : ZMod N) * χ (s : ZMod N)⁻¹ʳ =
        χ (-(k : ZMod N) * (s : ZMod N)⁻¹ʳ) := by
    intro χ
    rw [← map_mul, ← map_mul, neg_one_mul]
  simp_rw [hmul]
  rw [DirichletCharacter.sum_characters_eq ℂ]
  simp only [mul_ring_inverse_eq_one_iff]
  by_cases h : IsUnit (s : ZMod N) ∧ (s : ZMod N) = -(k : ZMod N)
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.symm⟩]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h ⟨hc.1, hc.2.symm⟩)]

/-- In the Type-II range the signed character pairing is the indicator of
`s = N - mn` with `N - mn` coprime to `N`. -/
lemma sum_chars_sign_mul_of_range (N : ℕ) [Fact (1 < N)] (k s : ℕ) (hk : 2 * k < N)
    (hs1 : N / 2 < s) (hs2 : s < N) :
    ∑ χ : DirichletCharacter ℂ N, χ (-1) * χ (k : ZMod N) * star (χ (s : ZMod N)) =
      if s = N - k ∧ (N - k).Coprime N then (N.totient : ℂ) else 0 := by
  have hN : 1 < N := Fact.out
  rw [sum_chars_sign_mul]
  have hcond : (IsUnit (s : ZMod N) ∧ (s : ZMod N) = -(k : ZMod N)) ↔
      (s = N - k ∧ (N - k).Coprime N) := by
    rw [ZMod.isUnit_iff_coprime]
    have hneg : ((s : ZMod N) = -(k : ZMod N)) ↔ N ∣ s + k := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    have hdvd : N ∣ s + k ↔ s + k = N := by
      constructor
      · rintro ⟨j, hj⟩
        have hj2 : N * j < N * 2 := by rw [← hj]; linarith
        have hjlt : j < 2 := Nat.lt_of_mul_lt_mul_left hj2
        interval_cases j <;> omega
      · intro h
        rw [h]
    have hsub : s + k = N ↔ s = N - k := by omega
    rw [hneg, hdvd, hsub]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h2 ▸ h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1 ▸ h2, h1⟩
  by_cases h : IsUnit (s : ZMod N) ∧ (s : ZMod N) = -(k : ZMod N)
  · rw [ite_eq_left h, ite_eq_left (hcond.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (hcond.mpr hc))]

private lemma sum_reflected_ite {N : ℕ} (k : ℕ) (hk : 2 * k < N) (hkpos : 0 < k) (c : ℕ → ℂ) :
    (∑ s ∈ reflectedRange N,
        c s * (if s = N - k ∧ (N - k).Coprime N then (N.totient : ℂ) else 0)) =
      (N.totient : ℂ) * (if (N - k).Coprime N then c (N - k) else 0) := by
  have hmem : N - k ∈ reflectedRange N := by
    rw [mem_reflectedRange_iff]
    omega
  have hcongr : ∀ s ∈ reflectedRange N,
      c s * (if s = N - k ∧ (N - k).Coprime N then (N.totient : ℂ) else 0) =
        if s = N - k then (if (N - k).Coprime N then c (N - k) * (N.totient : ℂ) else 0) else 0 := by
    intro s _
    by_cases hs : s = N - k
    · subst hs
      by_cases hc : (N - k).Coprime N <;> simp [hc]
    · simp [hs]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq', ite_eq_left hmem]
  by_cases hc : (N - k).Coprime N
  · rw [ite_eq_left hc, ite_eq_left hc]
    ring
  · rw [ite_eq_right hc, ite_eq_right hc]
    ring

/-- **Character orthogonality.** `Σ_χ χ(-1)·D_χ·conj(P_χ) = φ(N)·T^×(N)` (MA3 §1, MA8 §1). -/
theorem sum_chars_bridge (U N : ℕ) [Fact (1 < N)] :
    ∑ χ : DirichletCharacter ℂ N, χ (-1) * Dchi U N χ * star (Pchi N χ) =
      (N.totient : ℂ) * (unitTypeIIAt U N : ℂ) := by
  have hexpand : ∀ χ : DirichletCharacter ℂ N,
      χ (-1) * Dchi U N χ * star (Pchi N χ) =
        ∑ p ∈ typeIIPairs U N, ∑ s ∈ reflectedRange N,
          ((truncatedMoebius U p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) *
            (ArithmeticFunction.vonMangoldt s : ℂ)) *
          (χ (-1) * χ ((p.1 * p.2 : ℕ) : ZMod N) * star (χ (s : ZMod N))) := by
    intro χ
    have hstar_real : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by simp
    unfold Dchi Pchi
    rw [star_sum]
    simp_rw [star_mul', hstar_real]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hrhs : (N.totient : ℂ) * (unitTypeIIAt U N : ℂ) =
      ∑ p ∈ typeIIPairs U N, (N.totient : ℂ) *
        (if (N - p.1 * p.2).Coprime N then
          (truncatedMoebius U p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) *
            (ArithmeticFunction.vonMangoldt (N - p.1 * p.2) : ℂ) else 0) := by
    unfold unitTypeIIAt
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hc : (N - p.1 * p.2).Coprime N
    · rw [ite_eq_left hc, ite_eq_left hc]
      push_cast
      ring
    · rw [ite_eq_right hc, ite_eq_right hc]
      simp
  simp_rw [hexpand]
  rw [hrhs, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp1, hp2, hp3⟩ := mem_typeIIPairs_iff.mp hp
  rw [Finset.sum_comm]
  have hinner : ∀ s ∈ reflectedRange N,
      (∑ χ : DirichletCharacter ℂ N,
        ((truncatedMoebius U p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) *
          (ArithmeticFunction.vonMangoldt s : ℂ)) *
        (χ (-1) * χ ((p.1 * p.2 : ℕ) : ZMod N) * star (χ (s : ZMod N)))) =
      ((truncatedMoebius U p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) *
        (ArithmeticFunction.vonMangoldt s : ℂ)) *
      (if s = N - p.1 * p.2 ∧ (N - p.1 * p.2).Coprime N then (N.totient : ℂ) else 0) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := mem_reflectedRange_iff.mp hs
    rw [← Finset.mul_sum, sum_chars_sign_mul_of_range N (p.1 * p.2) s hp3 hs1 hs2]
  rw [Finset.sum_congr rfl hinner]
  exact sum_reflected_ite (p.1 * p.2) hp3 (Nat.mul_pos (by omega) (by omega)) _

/-! ## The bridge identity -/

open Classical in
/-- The sign `χ(-1) ∈ {1, -1}` as an integer. -/
def charSign (N : ℕ) (χ : DirichletCharacter ℂ N) : ℤ :=
  if χ (-1) = 1 then 1 else -1

lemma charSign_cast (N : ℕ) (χ : DirichletCharacter ℂ N) : (charSign N χ : ℂ) = χ (-1) := by
  unfold charSign
  split_ifs with h
  · simp [h]
  · simp only [Int.cast_neg, Int.cast_one]
    have hsq : χ (-1) ^ 2 = 1 := by
      rw [sq, ← map_mul]
      have h1 : (-1 : ZMod N) * (-1 : ZMod N) = 1 := by ring
      rw [h1, map_one]
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact absurd h1 h
    · exact h1.symm

lemma charSign_mem (N : ℕ) (χ : DirichletCharacter ℂ N) :
    charSign N χ = 1 ∨ charSign N χ = -1 := by
  unfold charSign
  split_ifs <;> simp

open Classical in
/-- The prescribed probe has coefficients in `{0, ±1}`, so its coefficient height is `F = 0`
(MA8 §1). -/
lemma signProbe_charSign_mem (N n : ℕ) (i : Fin n → Option (DirichletCharacter ℂ N)) :
    signProbe (charSign N) n i = 0 ∨ signProbe (charSign N) n i = 1 ∨
      signProbe (charSign N) n i = -1 := by
  by_cases h : ∃ χ : DirichletCharacter ℂ N, ∃ s : Finset (Fin n), s.card = 2 ∧ i = signTuple χ s
  · obtain ⟨χ, s, hs, rfl⟩ := h
    rcases charSign_mem N χ with h1 | h1
    · right; left
      rw [signProbe_signTuple (charSign N) χ s hs, h1]
    · right; right
      rw [signProbe_signTuple (charSign N) χ s hs, h1]
  · left
    exact signProbe_eq_zero_of_not_support (charSign N) i (fun χ s hs hi => h ⟨χ, s, hs, hi⟩)

/-- The leg `a` of the bridge: `a(χ) = D_χ`, `a(1) = 1`. -/
def bridgeA (U N : ℕ) : Option (DirichletCharacter ℂ N) → ℂ
  | some χ => Dchi U N χ
  | none => 1

/-- The leg `b` of the bridge: `b(χ) = conj P_χ`, `b(1) = 0`. -/
def bridgeB (N : ℕ) : Option (DirichletCharacter ℂ N) → ℂ
  | some χ => star (Pchi N χ)
  | none => 0

/-- On a prescribed support tuple the first split power is `2·D_χ·conj P_χ` (MA8 §1). -/
lemma splitPower_one_bridge (U N n : ℕ) (χ : DirichletCharacter ℂ N)
    (s : Finset (Fin n)) (hs : s.card = 2) :
    splitPower n 1 (bridgeA U N) (bridgeB N) (signTuple χ s) =
      2 * Dchi U N χ * star (Pchi N χ) := by
  rw [splitPower_one_signTuple (bridgeA U N) (bridgeB N) rfl rfl χ s hs, bridgeA, bridgeB]

open Classical in
/-- **The sign-normalized character bilinear bridge identity** (MA1 §5, corrected in MA8 §1):
with `I = Chars ⊕ {1}`, `a(χ) = D_χ`, `b(χ) = conj P_χ`, `a(1) = 1`, `b(1) = 0` and the probe
`f = χ(-1)` on the tuples with exactly two equal character coordinates and units elsewhere,
`splitDot f 1 a b = n(n-1)·φ(N)·T^×(N)`. -/
theorem sign_normalized_bridge (U N n : ℕ) [Fact (1 < N)] :
    splitDot (signProbe (charSign N) n) 1 (bridgeA U N) (bridgeB N) =
      (n * (n - 1) : ℂ) * (N.totient : ℂ) * (unitTypeIIAt U N : ℂ) := by
  rw [splitDot_signProbe_one (charSign N) (bridgeA U N) (bridgeB N) rfl rfl]
  simp_rw [charSign_cast, bridgeA, bridgeB]
  rw [sum_chars_bridge]
  ring

open Classical in
/-- The same identity in MA1 §5's form, with `2·C(n,2)` in place of `n(n-1)`. -/
theorem sign_normalized_bridge_choose (U N n : ℕ) [Fact (1 < N)] :
    splitDot (signProbe (charSign N) n) 1 (bridgeA U N) (bridgeB N) =
      2 * (n.choose 2 : ℂ) * (N.totient : ℂ) * (unitTypeIIAt U N : ℂ) := by
  rw [sign_normalized_bridge, two_mul_choose_two_cast ℂ n]

/-! ## `rawTypeII = T^× + R_N`, and the failure of MA1 §5's literal `hbridge` -/

/-- The cutoff `U = ⌊N^(1/5)⌋₊` of `rawTypeII`. -/
def cutU (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊

/-- `T^×` at the cutoff of `rawTypeII`. -/
noncomputable def unitTypeII (N : ℕ) : ℝ := unitTypeIIAt (cutU N) N

/-- `R_N` at the cutoff of `rawTypeII`. -/
noncomputable def nonUnitTypeII (N : ℕ) : ℝ := nonUnitTypeIIAt (cutU N) N

/-- The raw Type-II sum splits into its unit-restricted part and the non-unit reflected part. -/
theorem rawTypeIIAt_eq_unit_add_nonUnit (U N : ℕ) :
    rawTypeIIAt U N = unitTypeIIAt U N + nonUnitTypeIIAt U N := by
  have h : rawTypeIIAt U N = ∑ p ∈ typeIIPairs U N,
      truncatedMoebius U p.1 * ArithmeticFunction.vonMangoldt p.2 *
        ArithmeticFunction.vonMangoldt (N - p.1 * p.2) := by
    unfold rawTypeIIAt typeIIPairs
    rw [Finset.sum_filter, Finset.sum_product]
  rw [h, unitTypeIIAt, nonUnitTypeIIAt, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> ring

/-- `rawTypeII N = T^×(N) + R_N` (MA8 §1). -/
theorem rawTypeII_eq_unit_add_nonUnit (N : ℕ) :
    rawTypeII N = unitTypeII N + nonUnitTypeII N :=
  rawTypeIIAt_eq_unit_add_nonUnit (cutU N) N

lemma cutoff_twelve : cutU 12 = 1 := by
  unfold cutU
  have hlt : ((12 : ℕ) : ℝ) ^ (1 / 5 : ℝ) < 2 := by
    calc
      ((12 : ℕ) : ℝ) ^ (1 / 5 : ℝ) < (32 : ℝ) ^ (1 / 5 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by norm_num
      _ = (2 : ℝ) ^ (((5 : ℕ) : ℝ) * (1 / 5 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = 2 := by norm_num
  apply (Nat.floor_eq_iff (Real.rpow_nonneg (by norm_num) _)).mpr
  constructor
  · exact Real.one_le_rpow (by norm_num) (by norm_num)
  · convert hlt using 1
    norm_num

lemma vonMangoldt_eight : ArithmeticFunction.vonMangoldt 8 = Real.log 2 := by
  rw [show 8 = 2 ^ 3 by norm_num,
    ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : 3 ≠ 0), vonMangoldt_two]

/-- At `N = 12` the non-unit reflected part is nonzero: `R_12 = -(log 2)^2`. -/
theorem nonUnitTypeII_twelve : nonUnitTypeII 12 = -(Real.log 2) ^ 2 := by
  unfold nonUnitTypeII
  rw [cutoff_twelve]
  unfold nonUnitTypeIIAt
  have hset : typeIIPairs 1 12 = {(2, 2)} := by decide
  rw [hset, Finset.sum_singleton]
  have hcop : ¬ Nat.Coprime 8 12 := by decide
  have hsub : (12 : ℕ) - 2 * 2 = 8 := by norm_num
  rw [hsub, ite_eq_right hcop, truncatedMoebius_one_two, vonMangoldt_two, vonMangoldt_eight]
  ring

/-- At `N = 12` the unit-restricted sum vanishes. -/
theorem unitTypeII_twelve : unitTypeII 12 = 0 := by
  unfold unitTypeII
  rw [cutoff_twelve]
  unfold unitTypeIIAt
  have hset : typeIIPairs 1 12 = {(2, 2)} := by decide
  rw [hset, Finset.sum_singleton]
  have hcop : ¬ Nat.Coprime 8 12 := by decide
  have hsub : (12 : ℕ) - 2 * 2 = 8 := by norm_num
  rw [hsub, ite_eq_right hcop]

/-- MA1 §5's literal `hbridge`, with `rawTypeII N` in place of `T^×(N)`, is false at `N = 12`:
`rawTypeII 12 ≠ T^×(12)`. -/
theorem rawTypeII_ne_unitTypeII_twelve : rawTypeII 12 ≠ unitTypeII 12 := by
  intro h
  have hsum := rawTypeII_eq_unit_add_nonUnit 12
  rw [h] at hsum
  have hzero : nonUnitTypeII 12 = 0 := by linarith
  rw [nonUnitTypeII_twelve] at hzero
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- Consequently `rawTypeII 12 = -(log 2)^2`. -/
theorem rawTypeII_twelve : rawTypeII 12 = -(Real.log 2) ^ 2 := by
  rw [rawTypeII_eq_unit_add_nonUnit, unitTypeII_twelve, nonUnitTypeII_twelve]
  ring

open Classical in
/-- MA1 §5's literal `hbridge`, with `rawTypeII N` in place of `T^×(N)`, fails at `N = 12` for
every degree `n ≥ 2` and the prescribed legs. -/
theorem ma1_hbridge_false_twelve (n : ℕ) (hn : 2 ≤ n) :
    splitDot (signProbe (charSign 12) n) 1 (bridgeA (cutU 12) 12) (bridgeB 12) ≠
      2 * (n.choose 2 : ℂ) * (Nat.totient 12 : ℂ) * (rawTypeII 12 : ℂ) := by
  have : Fact (1 < 12) := ⟨by norm_num⟩
  rw [sign_normalized_bridge_choose (cutU 12) 12 n]
  change 2 * (n.choose 2 : ℂ) * (Nat.totient 12 : ℂ) * (unitTypeII 12 : ℂ) ≠ _
  rw [unitTypeII_twelve, rawTypeII_twelve]
  intro h
  have h' : ((0 : ℝ) : ℂ) =
      (((2 * (n.choose 2 : ℝ) * (Nat.totient 12 : ℝ) * (-(Real.log 2) ^ 2)) : ℝ) : ℂ) := by
    have hl : (2 * (n.choose 2 : ℂ) * (Nat.totient 12 : ℂ) * ((0 : ℝ) : ℂ)) = ((0 : ℝ) : ℂ) := by
      simp
    have hr : (2 * (n.choose 2 : ℂ) * (Nat.totient 12 : ℂ) * ((-(Real.log 2) ^ 2 : ℝ) : ℂ)) =
        (((2 * (n.choose 2 : ℝ) * (Nat.totient 12 : ℝ) * (-(Real.log 2) ^ 2)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [← hl, ← hr]
    exact h
  have hR : (0 : ℝ) = -(2 * (n.choose 2 : ℝ) * (Nat.totient 12 : ℝ) * (Real.log 2) ^ 2) := by
    have h0 := Complex.ofReal_injective h'
    linear_combination h0
  have hpos : 0 < 2 * (n.choose 2 : ℝ) * (Nat.totient 12 : ℝ) * (Real.log 2) ^ 2 := by
    have hc : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hp : 0 < (Nat.totient 12 : ℝ) := by norm_num
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

open Classical in
/-- The bridge at the cutoff of `rawTypeII`, with `T^×(N) = rawTypeII N - R_N` made explicit. -/
theorem sign_normalized_bridge_rawTypeII (N n : ℕ) [Fact (1 < N)] :
    splitDot (signProbe (charSign N) n) 1 (bridgeA (cutU N) N) (bridgeB N) =
      (n * (n - 1) : ℂ) * (N.totient : ℂ) * ((rawTypeII N - nonUnitTypeII N : ℝ) : ℂ) := by
  have h : rawTypeII N - nonUnitTypeII N = unitTypeII N := by
    have hsum := rawTypeII_eq_unit_add_nonUnit N
    linarith
  rw [h]
  exact sign_normalized_bridge (cutU N) N n

end

#print axioms B1B1Port.MA10.splitDot_signProbe_one
#print axioms B1B1Port.MA10.signProbe_charSign_mem
#print axioms B1B1Port.MA10.sum_chars_sign_mul_of_range
#print axioms B1B1Port.MA10.sum_chars_bridge
#print axioms B1B1Port.MA10.sign_normalized_bridge
#print axioms B1B1Port.MA10.sign_normalized_bridge_choose
#print axioms B1B1Port.MA10.sign_normalized_bridge_rawTypeII
#print axioms B1B1Port.MA10.rawTypeII_eq_unit_add_nonUnit
#print axioms B1B1Port.MA10.nonUnitTypeII_twelve
#print axioms B1B1Port.MA10.rawTypeII_ne_unitTypeII_twelve
#print axioms B1B1Port.MA10.ma1_hbridge_false_twelve

end B1B1Port.MA10
