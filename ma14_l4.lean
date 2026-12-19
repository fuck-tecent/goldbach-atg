import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerLocal

/-!
# MA14 §5 (L4) — full line vanishing and degree/rate eligibility

Checked against the **real** library definitions
(`OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPower` / `SplitPowerLocal`):

* `splitPower n j a b i = coeff_j ( ∏ k, (a (i k) + X * b (i k)) )`
* `splitDot f j a b = ∑ i, f i * splitPower n j a b i`
* `PairVanishes f θ a b : ∀ j, (j : ℝ) ≤ θ * n → splitDot f j a b = 0`
* `norm_splitDot_step`'s vanishing hypothesis is
  `0 < P → ∀ t, PairVanishes f θ' (a - e) (b + t • e)`.

The scoped model is the ordered pair-supported `f = M` root-degree candidate of MA4–MA7 /
MA14 §1, in Branch 2 (`I = Q ⊕ P ⊕ {1}`, `a(q)=α_q`, `a(p)=a(1)=1`, `b(q)=b(1)=0`,
`b(p)=β_p`, `f = M_qp` on the `n(n−1)` ordered tuples with one `q`, one `p`, `n−2` units,
`e(q)=ε_q`, `e(p)=η_p`, `e(1)=δ`).

The perturbation used here is `ε_q = α_q`, `η_p = 1`, `δ` arbitrary: the base atom `a − e`
then vanishes on the `q`- and on the `p`-coordinate of every supported tuple, so each
supported split-power polynomial is divisible by `X²`.  No arithmetic property of `M` is used.
-/

open OAI.NumberTheory.Transcendence.Tensor.Dual
open Finset

namespace MA14L4

section General

variable {I R : Type*} [CommRing R]

/-- If the base atom vanishes at two distinct coordinates of a tuple, the split power of
that tuple vanishes in degrees `0` and `1`. -/
lemma splitPower_eq_zero_of_two_zeros {n : ℕ} (j : ℕ) (hj : j ≤ 1)
    (a b : I → R) (i : Fin n → I) {k l : Fin n} (hkl : k ≠ l)
    (hk : a (i k) = 0) (hl : a (i l) = 0) :
    splitPower n j a b i = 0 := by
  rw [splitPower_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hs
  have hnotboth : ¬ (k ∈ s ∧ l ∈ s) := by
    rintro ⟨hk', hl'⟩
    have hsub : ({k, l} : Finset (Fin n)) ⊆ s :=
      Finset.insert_subset_iff.mpr ⟨hk', Finset.singleton_subset_iff.mpr hl'⟩
    have h2 : 2 ≤ s.card := by
      have hc : ({k, l} : Finset (Fin n)).card = 2 := Finset.card_pair hkl
      rw [← hc]
      exact Finset.card_le_card hsub
    omega
  have hprod : ∏ x ∈ univ \ s, a (i x) = 0 := by
    by_cases hks : k ∈ s
    · have hls : l ∉ s := fun h => hnotboth ⟨hks, h⟩
      exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hls⟩) hl
    · exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hks⟩) hk
  rw [hprod, mul_zero]

/-- The same statement at the level of `splitDot`: if every tuple in the support of `f`
carries two distinct coordinates on which the base atom vanishes, then `splitDot f j a b = 0`
for `j ≤ 1`. -/
lemma splitDot_eq_zero_of_two_zeros [Finite I] {n : ℕ} (f : (Fin n → I) → ℤ)
    (a b : I → R) (j : ℕ) (hj : j ≤ 1)
    (hsupp : ∀ i, f i ≠ 0 → ∃ k l : Fin n, k ≠ l ∧ a (i k) = 0 ∧ a (i l) = 0) :
    splitDot f j a b = 0 := by
  let := Fintype.ofFinite (Fin n → I)
  rw [splitDot_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : f i = 0
  · simp [h]
  · obtain ⟨k, l, hkl, hk, hl⟩ := hsupp i h
    rw [splitPower_eq_zero_of_two_zeros j hj a b i hkl hk hl, mul_zero]

/-- Hence `PairVanishes f θ a b` holds for every `θ` with `θ * n < 2`, i.e. for the whole
`R = 1` range `1 ≤ θ * n < 2`. -/
theorem pairVanishes_of_two_zeros [Finite I] {n : ℕ} (f : (Fin n → I) → ℤ)
    (a b : I → R) {θ : ℝ} (hθ1 : 1 ≤ θ * n) (hθ2 : θ * n < 2)
    (hsupp : ∀ i, f i ≠ 0 → ∃ k l : Fin n, k ≠ l ∧ a (i k) = 0 ∧ a (i l) = 0) :
    PairVanishes f θ a b := by
  have _ := hθ1
  intro j hj
  have hj1 : j ≤ 1 := by
    have h2 : (j : ℝ) < 2 := lt_of_le_of_lt hj hθ2
    have h2' : j < 2 := by exact_mod_cast h2
    omega
  exact splitDot_eq_zero_of_two_zeros f a b j hj1 hsupp

end General

/-! ## The scoped model -/

/-- The index type `I = Q ⊕ P ⊕ {1}` of MA4–MA7. -/
abbrev Idx (Q P : Type) := Q ⊕ P ⊕ Unit

/-- `a(q) = α_q`, `a(p) = a(1) = 1`. -/
def rootA {Q P K : Type} [One K] (α : Q → K) : Idx Q P → K
  | Sum.inl q => α q
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 1

/-- `b(q) = b(1) = 0`, `b(p) = β_p`. -/
def rootB {Q P K : Type} [Zero K] (β : P → K) : Idx Q P → K
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl p) => β p
  | Sum.inr (Sum.inr _) => 0

/-- The Branch-2 perturbation `e(q) = α_q`, `e(p) = 1`, `e(1) = δ`. -/
def rootE {Q P K : Type} [One K] (α : Q → K) (δ : K) : Idx Q P → K
  | Sum.inl q => α q
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => δ

/-- Ordered pair-supported tuples: one `q`, one `p` at distinct positions, units elsewhere. -/
def IsOrdPairTuple {Q P : Type} {n : ℕ} (q : Q) (p : P) (i : Fin n → Q ⊕ P ⊕ Unit) : Prop :=
  ∃ k l : Fin n, k ≠ l ∧ i k = Sum.inl q ∧ i l = Sum.inr (Sum.inl p) ∧
    ∀ m, m ≠ k → m ≠ l → i m = Sum.inr (Sum.inr ())

/-- The ordered pair-supported functional `f = M` (MA6 §1): the coefficient `M q p` on each of
the `n(n−1)` ordered tuples carrying `q`, `p` and `n−2` unit coordinates. -/
noncomputable def ordPairWeight {Q P : Type} [Fintype Q] [Fintype P] (M : Q → P → ℤ)
    {n : ℕ} (i : Fin n → Q ⊕ P ⊕ Unit) : ℤ :=
  open Classical in
  ∑ q : Q, ∑ p : P, if IsOrdPairTuple q p i then M q p else 0

lemma ordPairWeight_ne_zero_imp {Q P : Type} [Fintype Q] [Fintype P] (M : Q → P → ℤ) {n : ℕ}
    {i : Fin n → Q ⊕ P ⊕ Unit} (h : ordPairWeight M i ≠ 0) :
    ∃ q p, IsOrdPairTuple q p i := by
  by_contra h'
  apply h
  unfold ordPairWeight
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : IsOrdPairTuple q p i
  · exact absurd hp (fun hp' => h' ⟨q, p, hp'⟩)
  · simp [hp]

/-- **L4, vanishing bullet.** For the ordered pair-supported `f = M` and the Branch-2
perturbation `e = (α, 1, δ)`, the full line-vanishing family
`∀ t, PairVanishes f θ' (a - e) (b + t • e)` holds for every `θ'` with `1 ≤ θ' n < 2`
(`R = 1`), for every commutative ring `K`, every `M`, and every `δ`. -/
theorem pairVanishes_root_perturbation {Q P K : Type} [Fintype Q] [Fintype P] [CommRing K]
    (M : Q → P → ℤ) (α : Q → K) (β : P → K) (δ : K) {n : ℕ} {θ' : ℝ}
    (hθ1 : 1 ≤ θ' * n) (hθ2 : θ' * n < 2) (t : K) :
    PairVanishes (ordPairWeight M (n := n)) θ'
      (rootA α - rootE α δ) (rootB β + t • rootE α δ) := by
  refine pairVanishes_of_two_zeros _ _ _ hθ1 hθ2 ?_
  intro i hi
  obtain ⟨q, p, k, l, hkl, hk, hl, _⟩ := ordPairWeight_ne_zero_imp M hi
  refine ⟨k, l, hkl, ?_, ?_⟩
  · simp [rootA, rootE, hk]
  · simp [rootA, rootE, hl]

/-- **L4, packaged.** For the scoped model there exist a copy number `n`, rates `θ < θ'`, and
atoms `a, b, e` such that simultaneously

* degree-one eligibility `1 ≤ θ n` (the `hj` hypothesis of `norm_splitDot_step` at `j = 1`);
* positive gain `0 < θ' − θ`;
* the assembler's numerical restrictions `4 < n`, `θ' < 1/4`, `0 ≤ θ ≤ θ' ≤ 1/2` (MA5 §2);
* the surviving Branch-2 order `R = ⌊θ' n⌋ = 1`, i.e. `1 ≤ θ' n < 2`;
* the full line-vanishing family `∀ t, PairVanishes f θ' (a − e) (b + t • e)`
  (the `hvan` hypothesis of `norm_splitDot_step`).

No arithmetic property of `M` is used: the statement holds for every `M`, every `α`, `β`, `δ`
and every commutative ring `K`. -/
theorem MA14_L4 {Q P K : Type} [Fintype Q] [Fintype P] [CommRing K]
    (M : Q → P → ℤ) (α : Q → K) (β : P → K) (δ : K) :
    ∃ (n : ℕ) (θ θ' : ℝ) (a b e : Idx Q P → K),
      1 ≤ θ * n ∧ 0 < θ' - θ ∧ 4 < n ∧ θ' < 1/4 ∧ 0 ≤ θ ∧ θ' ≤ 1 / 2 ∧
      1 ≤ θ' * n ∧ θ' * n < 2 ∧
      ∀ t : K, PairVanishes (ordPairWeight M (n := n)) θ' (a - e) (b + t • e) := by
  refine ⟨5, 1 / 5, 11 / 50, rootA α, rootB β, rootE α δ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t
    exact pairVanishes_root_perturbation M α β δ (by norm_num) (by norm_num) t

end MA14L4

#print axioms MA14L4.MA14_L4
#print axioms MA14L4.pairVanishes_root_perturbation
#print axioms MA14L4.pairVanishes_of_two_zeros
