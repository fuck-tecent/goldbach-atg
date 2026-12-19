import Mathlib
import atg_type_ii
import ma2_prime_power
import ma4_root_degree
import ma11b2_b4

/-!
# MA2 §4: uniform all-conjugates house bounds for the prime-power character format

`ATG.md` MA2 §4 claims, for the unweighted prime-power components `A_χ(r)`, `B_χ(s)` of MA2 §3:

* roots of unity retain modulus one under every embedding `σ : qbar →+* ℂ`, so character values
  have house at most one;
* crude summation therefore gives polynomial-in-`N` houses, i.e. `B = O(log N)` after the
  normalization `2^B = house`;
* splitting the truncated Möbius weight `a_m = Σ_{d | m, d > U} μ(d)` into its signed divisor terms
  reduces every coordinate to house at most one, at the cost of a larger format.

This file proves all three statements, uniformly in the character `χ`, the modulus `N`, the cutoff
`U`, the indices `r, s`, and the embedding `σ`.  The bound is stated in the framework's own
vocabulary (`IntegralAtom`, `AllConjugateHouse`, `SourceCheap` of `ma11b2_b4.lean`), so the
resulting atoms are directly usable as cheap legs once a `TP` predicate is supplied.

## Main results

* `norm_map_eq_one_of_pow_eq_one`: a root of unity of `qbar` has modulus exactly one under every
  `σ : qbar →+* ℂ`.
* `norm_map_charVal_le_one`, `norm_map_conjCharVal_le_one`, `norm_map_char_apply_le_one`: every
  character value (and its conjugate) has modulus at most one under every `σ : qbar →+* ℂ`, and
  also under every endomorphism `σ : ℂ →+* ℂ`.
* `norm_map_AchiBar_le`: for every `σ`,

  ```text
  ‖σ(A_χ(r))‖ ≤ Σ_{(m,n) ∈ typeIIPairs U N, n = r} |a_m|,
  ```

  with a right-hand side independent of `χ` and `σ`; `norm_map_Achi_le` is the same statement for
  `σ : ℂ →+* ℂ` on the complex component of `ma2_prime_power.lean`.
* `AchiAtom_allConjugateHouse_two_logb`, `charFormat_allConjugateHouse_two_logb`,
  `charBaseAtom_allConjugateHouse`, `charDirAtom_allConjugateHouse`: the framework predicate
  `AllConjugateHouse B` holds for the base atom `r ↦ A_χ(r)`, the reflected-prime atoms
  `s ↦ B_χ(s)`, `s ↦ conj B_χ(s)` and the joint atoms indexed by `(χ, r)` and `(χ, s)`, with the
  common parameter

  ```text
  B = 2·log₂ N   (house ≤ N(N+1)/2 ≤ N²),
  ```

  uniformly in `χ`, `U`, `r`, `s` and `σ`.
* `AchiAtom_integralAtom`, `BchiAtom_integralAtom`, `conjBchiAtom_integralAtom`: the same atoms are
  integral; `AchiAtom_sourceCheap` and `conjBchiAtom_sourceCheap` package both halves, leaving
  `TP` as the only remaining obligation for a cheap leg.
* `splitBaseAtom_allConjugateHouse`: the split (signed divisor) format has house at most one per
  coordinate (`B = 0`), `AchiBar_eq_sum_splitBaseAtom` shows that it sums back to `A_χ(r)`, and
  `card_splitIndex` records the cardinality of the larger format.

## Scope

The literal weighted atom `(D_χ, conj P_χ)` of MA1 §5 is *not* covered: its coordinates are sums of
`Λ(r) = log p` weighted by algebraic integers, so they are transcendental unless they vanish (this
last statement is paper-level, from Baker's theorem on linear forms in logarithms) and have no house
at all in general.  The logarithmic weights must stay outside the algebraic atom, exactly as in
MA2 §3.  No `TP`-cheapness, no assembler conclusion and no Type-II estimate is claimed.
-/

namespace B1B1Port.MA2House

open scoped BigOperators
open B1B1Port.ATGTypeII B1B1Port.MA10 B1B1Port.MA2 B1B1Port.MA4 B1B1Port.MA11B

noncomputable section

/-! ## 1. Algebraic integers of `ℂ` as elements of `qbar` -/

/-- Every algebraic integer of `ℂ` lies in `qbar`. -/
lemma mem_qbar_of_isIntegral {x : ℂ} (h : IsIntegral ℤ x) : x ∈ qbar :=
  (mem_algebraicClosure_iff' (F := ℚ) (E := ℂ)).mpr (IsIntegral.tower_top h)

/-- The coercion `qbar → ℂ` commutes with finite sums. -/
lemma qbar_coe_sum {ι : Type*} (S : Finset ι) (f : ι → qbar) :
    ((∑ i ∈ S, f i : qbar) : ℂ) = ∑ i ∈ S, (f i : ℂ) := by
  simp

/-- The coercion `qbar → ℂ` commutes with products. -/
lemma qbar_coe_mul (a b : qbar) : ((a * b : qbar) : ℂ) = (a : ℂ) * (b : ℂ) := by
  simp

/-! ## 2. Character values in `qbar` are zero or roots of unity -/

/-- Every value of a Dirichlet character is an algebraic integer: `0` on nonunits, a root of unity
on units.  This is the `NeZero N` version of `B1B1Port.MA2.isIntegral_char_apply`, which assumes
`Fact (1 < N)`. -/
lemma isIntegral_char_apply' (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (a : ZMod N) :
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

/-- The complex conjugate of a character value is an algebraic integer. -/
lemma isIntegral_star_char_apply' (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    IsIntegral ℤ (star (χ a)) := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hcard_pos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
    have hpow' : (χ (u : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← map_pow]
      have hu : ((u : ZMod N) ^ Fintype.card (ZMod N)ˣ : ZMod N) = 1 := by
        rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
      rw [hu]
      exact χ.map_one
    have hpow : (star (χ (u : ZMod N))) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← star_pow, hpow', star_one]
    exact IsIntegral.of_pow hcard_pos (by rw [hpow]; exact isIntegral_one)
  · rw [MulChar.map_nonunit χ ha, star_zero]
    exact isIntegral_zero

/-- The character value `χ a` as an element of `qbar`. -/
def charVal (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (a : ZMod N) : qbar :=
  ⟨χ a, mem_qbar_of_isIntegral (isIntegral_char_apply' N χ a)⟩

/-- The conjugated character value `conj (χ a)` as an element of `qbar`. -/
def conjCharVal (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (a : ZMod N) : qbar :=
  ⟨star (χ a), mem_qbar_of_isIntegral (isIntegral_star_char_apply' N χ a)⟩

@[simp] lemma charVal_coe (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    (charVal N χ a : ℂ) = χ a := rfl

@[simp] lemma conjCharVal_coe (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    (conjCharVal N χ a : ℂ) = star (χ a) := rfl

lemma charVal_pow_eq_one (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) {a : ZMod N}
    (ha : IsUnit a) :
    charVal N χ a ^ Fintype.card (ZMod N)ˣ = 1 := by
  obtain ⟨u, rfl⟩ := ha
  apply Subtype.ext
  change (χ (u : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1
  rw [← map_pow]
  have hu : ((u : ZMod N) ^ Fintype.card (ZMod N)ˣ : ZMod N) = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
  rw [hu]
  exact χ.map_one

lemma charVal_eq_zero (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) {a : ZMod N}
    (ha : ¬IsUnit a) :
    charVal N χ a = 0 := by
  apply Subtype.ext
  change χ a = 0
  exact MulChar.map_nonunit χ ha

lemma conjCharVal_pow_eq_one (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) {a : ZMod N}
    (ha : IsUnit a) :
    conjCharVal N χ a ^ Fintype.card (ZMod N)ˣ = 1 := by
  obtain ⟨u, rfl⟩ := ha
  apply Subtype.ext
  change (star (χ (u : ZMod N))) ^ Fintype.card (ZMod N)ˣ = 1
  rw [← star_pow]
  have hpow' : (χ (u : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← map_pow]
    have hu : ((u : ZMod N) ^ Fintype.card (ZMod N)ˣ : ZMod N) = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    rw [hu]
    exact χ.map_one
  rw [hpow', star_one]

lemma conjCharVal_eq_zero (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) {a : ZMod N}
    (ha : ¬IsUnit a) :
    conjCharVal N χ a = 0 := by
  apply Subtype.ext
  change star (χ a) = 0
  rw [MulChar.map_nonunit χ ha, star_zero]

/-- Character values are algebraic integers in `qbar`: they are `0` or roots of unity there. -/
lemma charVal_isIntegral (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    IsIntegral ℤ (charVal N χ a) := by
  by_cases ha : IsUnit a
  · have hcard_pos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
    exact IsIntegral.of_pow hcard_pos (by rw [charVal_pow_eq_one N χ ha]; exact isIntegral_one)
  · rw [charVal_eq_zero N χ ha]
    exact isIntegral_zero

/-- Conjugated character values are algebraic integers in `qbar`. -/
lemma conjCharVal_isIntegral (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    IsIntegral ℤ (conjCharVal N χ a) := by
  by_cases ha : IsUnit a
  · have hcard_pos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
    exact IsIntegral.of_pow hcard_pos (by rw [conjCharVal_pow_eq_one N χ ha]; exact isIntegral_one)
  · rw [conjCharVal_eq_zero N χ ha]
    exact isIntegral_zero

/-! ## 3. Roots of unity retain modulus one under every embedding -/

/-- **MA2 §4, first sentence.** A root of unity of `qbar` has modulus exactly one under every
embedding `σ : qbar →+* ℂ`. -/
theorem norm_map_eq_one_of_pow_eq_one {x : qbar} {k : ℕ} (hk : 0 < k) (h : x ^ k = 1)
    (σ : qbar →+* ℂ) : ‖σ x‖ = 1 := by
  have hσ : (σ x) ^ k = 1 := by rw [← map_pow, h, map_one]
  have hn : ‖σ x‖ ^ k = 1 := by rw [← norm_pow, hσ, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg (σ x)) hk.ne').mp hn

/-- Every embedding of `qbar` sends a character value to a complex number of modulus at most one.
The bound is independent of `χ`, `N`, `a` and `σ`. -/
theorem norm_map_charVal_le_one (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (a : ZMod N)
    (σ : qbar →+* ℂ) : ‖σ (charVal N χ a)‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · have hcard_pos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
    rw [norm_map_eq_one_of_pow_eq_one hcard_pos (charVal_pow_eq_one N χ ha) σ]
  · rw [charVal_eq_zero N χ ha, map_zero, norm_zero]
    exact zero_le_one

/-- The same bound for conjugated character values. -/
theorem norm_map_conjCharVal_le_one (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (a : ZMod N)
    (σ : qbar →+* ℂ) : ‖σ (conjCharVal N χ a)‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · have hcard_pos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
    rw [norm_map_eq_one_of_pow_eq_one hcard_pos (conjCharVal_pow_eq_one N χ ha) σ]
  · rw [conjCharVal_eq_zero N χ ha, map_zero, norm_zero]
    exact zero_le_one

/-- The same statement directly for endomorphisms of `ℂ`: every `σ : ℂ →+* ℂ` sends a character
value to a complex number of modulus at most one. -/
theorem norm_map_char_apply_le_one (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (a : ZMod N)
    (σ : ℂ →+* ℂ) : ‖σ (χ a)‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hcard_pos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
    have hpow : (σ (χ (u : ZMod N))) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← map_pow, ← map_pow]
      have hu : ((u : ZMod N) ^ Fintype.card (ZMod N)ˣ : ZMod N) = 1 := by
        rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
      rw [hu, χ.map_one, map_one]
    have hn : ‖σ (χ (u : ZMod N))‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) hcard_pos.ne').mp hn]
  · rw [MulChar.map_nonunit χ ha, map_zero, norm_zero]
    exact zero_le_one

/-! ## 4. The prime-power components as `qbar`-valued atoms -/

/-- Integer form of the truncated Möbius weight `a_m = Σ_{d | m, d > U} μ(d)`. -/
def truncMoebiusInt (U m : ℕ) : ℤ :=
  ∑ d ∈ m.divisors.filter (fun d => U < d), ArithmeticFunction.moebius d

lemma truncMoebiusInt_cast_real (U m : ℕ) : (truncMoebiusInt U m : ℝ) = truncatedMoebius U m := by
  unfold truncMoebiusInt truncatedMoebius
  push_cast
  rfl

/-- The unweighted Type-II component `A_χ(r) = Σ_{(m,n) ∈ typeIIPairs U N, n = r} a_m·χ(m n)` of
MA2 §3 (there written `a_m·χ(m r)`), as an algebraic integer in `qbar`. -/
def AchiBar (U N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (r : ℕ) : qbar :=
  ∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r),
    (truncMoebiusInt U p.1 : qbar) * charVal N χ ((p.1 * p.2 : ℕ) : ZMod N)

/-- The reflected-prime component `B_χ(s) = if N/2 < s < N then χ(s) else 0` of MA2 §3, as an
algebraic integer in `qbar`. -/
def BchiBar (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℕ) : qbar :=
  if s ∈ reflectedRange N then charVal N χ (s : ZMod N) else 0

/-- The conjugated reflected-prime component `conj B_χ(s)`, as an algebraic integer in `qbar`. -/
def conjBchiBar (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℕ) : qbar :=
  if s ∈ reflectedRange N then conjCharVal N χ (s : ZMod N) else 0

/-- `AchiBar` is the `qbar` avatar of the MA2 §3 component `Achi`. -/
theorem AchiBar_coe (U N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (r : ℕ) :
    (AchiBar U N χ r : ℂ) = Achi U N χ r := by
  unfold AchiBar Achi
  rw [qbar_coe_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hz : ((truncMoebiusInt U p.1 : qbar) : ℂ) = (truncatedMoebius U p.1 : ℂ) := by
    have h1 : ((truncMoebiusInt U p.1 : qbar) : ℂ) = (truncMoebiusInt U p.1 : ℂ) := by simp
    have h2 : (truncMoebiusInt U p.1 : ℂ) = (truncatedMoebius U p.1 : ℂ) := by
      rw [← truncMoebiusInt_cast_real U p.1]
      norm_cast
    exact h1.trans h2
  simp only [qbar_coe_mul, hz, charVal_coe]

/-- `BchiBar` is the `qbar` avatar of the MA2 §3 component `Bchi`. -/
theorem BchiBar_coe (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℕ) :
    (BchiBar N χ s : ℂ) = Bchi N χ s := by
  unfold BchiBar Bchi
  split_ifs with hs
  · rfl
  · rfl

/-- `conjBchiBar` is the `qbar` avatar of `star (Bchi N χ s)`. -/
theorem conjBchiBar_coe (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℕ) :
    (conjBchiBar N χ s : ℂ) = star (Bchi N χ s) := by
  unfold conjBchiBar Bchi
  split_ifs with hs
  · rfl
  · simp

/-- Every coordinate `A_χ(r)` is an algebraic integer. -/
theorem AchiBar_isIntegral (U N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (r : ℕ) :
    IsIntegral ℤ (AchiBar U N χ r) := by
  unfold AchiBar
  apply IsIntegral.sum
  intro p _
  apply IsIntegral.mul
  · exact isIntegral_intCast (truncMoebiusInt U p.1)
  · exact charVal_isIntegral N χ ((p.1 * p.2 : ℕ) : ZMod N)

/-- Every coordinate `B_χ(s)` is an algebraic integer. -/
theorem BchiBar_isIntegral (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℕ) :
    IsIntegral ℤ (BchiBar N χ s) := by
  unfold BchiBar
  split_ifs with hs
  · exact charVal_isIntegral N χ (s : ZMod N)
  · exact isIntegral_zero

/-- Every coordinate `conj B_χ(s)` is an algebraic integer. -/
theorem conjBchiBar_isIntegral (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℕ) :
    IsIntegral ℤ (conjBchiBar N χ s) := by
  unfold conjBchiBar
  split_ifs with hs
  · exact conjCharVal_isIntegral N χ (s : ZMod N)
  · exact isIntegral_zero

/-! ## 5. The uniform all-conjugates house bound -/

/-- **MA2 §4 house bound for `A_χ(r)`.** For every embedding `σ : qbar →+* ℂ`,

```text
‖σ(A_χ(r))‖ ≤ Σ_{(m,n) ∈ typeIIPairs U N, n = r} |a_m|,
```

with a right-hand side independent of `χ` and `σ`. -/
theorem norm_map_AchiBar_le (U N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (r : ℕ)
    (σ : qbar →+* ℂ) :
    ‖σ (AchiBar U N χ r)‖ ≤
      ∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r), |truncatedMoebius U p.1| := by
  unfold AchiBar
  rw [map_sum]
  calc
    ‖∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r),
        σ ((truncMoebiusInt U p.1 : qbar) * charVal N χ ((p.1 * p.2 : ℕ) : ZMod N))‖
        ≤ ∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r),
            ‖σ ((truncMoebiusInt U p.1 : qbar) * charVal N χ ((p.1 * p.2 : ℕ) : ZMod N))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r), |truncatedMoebius U p.1| := by
      apply Finset.sum_le_sum
      intro p _
      rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
      calc
        |(truncMoebiusInt U p.1 : ℝ)| * ‖σ (charVal N χ ((p.1 * p.2 : ℕ) : ZMod N))‖
            ≤ |(truncMoebiusInt U p.1 : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left
            (norm_map_charVal_le_one N χ ((p.1 * p.2 : ℕ) : ZMod N) σ) (abs_nonneg _)
        _ = |truncatedMoebius U p.1| := by rw [mul_one, truncMoebiusInt_cast_real]

/-- **MA2 §4 house bound for `B_χ(s)`**: every conjugate has modulus at most one. -/
theorem norm_map_BchiBar_le_one (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℕ)
    (σ : qbar →+* ℂ) : ‖σ (BchiBar N χ s)‖ ≤ 1 := by
  unfold BchiBar
  split_ifs with hs
  · exact norm_map_charVal_le_one N χ (s : ZMod N) σ
  · rw [map_zero, norm_zero]
    exact zero_le_one

/-- **MA2 §4 house bound for `conj B_χ(s)`**: every conjugate has modulus at most one. -/
theorem norm_map_conjBchiBar_le_one (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℕ)
    (σ : qbar →+* ℂ) : ‖σ (conjBchiBar N χ s)‖ ≤ 1 := by
  unfold conjBchiBar
  split_ifs with hs
  · exact norm_map_conjCharVal_le_one N χ (s : ZMod N) σ
  · rw [map_zero, norm_zero]
    exact zero_le_one

/-- The same bound stated directly for endomorphisms of `ℂ` on the MA2 §3 complex component. -/
theorem norm_map_Achi_le (U N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (r : ℕ)
    (σ : ℂ →+* ℂ) :
    ‖σ (Achi U N χ r)‖ ≤
      ∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r), |truncatedMoebius U p.1| := by
  unfold Achi
  rw [map_sum]
  calc
    ‖∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r),
        σ ((truncatedMoebius U p.1 : ℂ) * χ ((p.1 * p.2 : ℕ) : ZMod N))‖
        ≤ ∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r),
            ‖σ ((truncatedMoebius U p.1 : ℂ) * χ ((p.1 * p.2 : ℕ) : ZMod N))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r), |truncatedMoebius U p.1| := by
      apply Finset.sum_le_sum
      intro p _
      have hz : (truncatedMoebius U p.1 : ℂ) = (truncMoebiusInt U p.1 : ℂ) := by
        rw [← truncMoebiusInt_cast_real U p.1]
        norm_cast
      rw [hz, map_mul, map_intCast, norm_mul, Complex.norm_intCast]
      calc
        |(truncMoebiusInt U p.1 : ℝ)| * ‖σ (χ ((p.1 * p.2 : ℕ) : ZMod N))‖
            ≤ |(truncMoebiusInt U p.1 : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left
            (norm_map_char_apply_le_one N χ ((p.1 * p.2 : ℕ) : ZMod N) σ) (abs_nonneg _)
        _ = |truncatedMoebius U p.1| := by rw [mul_one, truncMoebiusInt_cast_real]

/-! ## 6. Polynomial-in-`N` normalization: `B = O(log N)` -/

/-- The fiber sum `Σ_{(m,n), n=r} |a_m|` is bounded by the full weight sum `Σ_{m ≤ N} |a_m|`. -/
theorem achiFiber_sum_le (U N r : ℕ) :
    (∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r), |truncatedMoebius U p.1|) ≤
      ∑ m ∈ Finset.range (N + 1), |truncatedMoebius U m| := by
  set S := (typeIIPairs U N).filter (fun p => p.2 = r)
  have hsub : S.image Prod.fst ⊆ Finset.range (N + 1) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    have hp' := mem_typeIIPairs_iff.mp (Finset.mem_filter.mp hp).1
    have hp2 : 1 ≤ p.2 := by omega
    have hle : p.1 ≤ p.1 * p.2 := by simpa using Nat.mul_le_mul_left p.1 hp2
    rw [Finset.mem_range]
    omega
  have hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have hx2 : x.2 = r := (Finset.mem_filter.mp hx).2
    have hy2 : y.2 = r := (Finset.mem_filter.mp hy).2
    exact Prod.ext hxy (hx2.trans hy2.symm)
  have himg : (∑ p ∈ S, |truncatedMoebius U p.1|) =
      ∑ m ∈ S.image Prod.fst, |truncatedMoebius U m| :=
    (Finset.sum_image (f := fun m => |truncatedMoebius U m|) (g := Prod.fst) hinj).symm
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => abs_nonneg _)

/-- The triangular sum `Σ_{m ≤ N} m` in `ℝ`. -/
lemma sum_range_succ_real (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), (m : ℝ)) = (N : ℝ) * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The weight sum `Σ_{m ≤ N} |a_m|` is at most `N(N+1)/2`. -/
theorem weightSum_le (U N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), |truncatedMoebius U m|) ≤ (N : ℝ) * (N + 1) / 2 := by
  calc
    (∑ m ∈ Finset.range (N + 1), |truncatedMoebius U m|)
        ≤ ∑ m ∈ Finset.range (N + 1), (m : ℝ) := by
      apply Finset.sum_le_sum
      intro m _
      exact abs_truncatedMoebius_le U m
    _ = (N : ℝ) * (N + 1) / 2 := sum_range_succ_real N

/-! ## 7. The framework's `AllConjugateHouse` and `IntegralAtom` for the character atoms -/

/-- `AllConjugateHouse` is monotone in the parameter `B`, so any larger shared parameter (for
instance one large enough to satisfy the assembler's format constraint `card I ≤ 2^B`) is also
valid. -/
lemma allConjugateHouse_mono {I : Type} {B B' : ℝ} {a : I → qbar}
    (h : AllConjugateHouse B a) (hBB : B ≤ B') : AllConjugateHouse B' a := by
  intro σ i
  have h1 : (2 : ℝ) ^ B ≤ (2 : ℝ) ^ B' :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hBB
  exact (h σ i).trans h1

/-- The MA2 §3 base atom `r ↦ A_χ(r)`, as a `qbar`-valued atom. -/
def AchiAtom (U N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) : ℕ → qbar := AchiBar U N χ

/-- The MA2 §3 direction atom `s ↦ B_χ(s)`, as a `qbar`-valued atom. -/
def BchiAtom (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) : ℕ → qbar := BchiBar N χ

/-- The MA2 §3 direction atom `s ↦ conj B_χ(s)`, as a `qbar`-valued atom. -/
def conjBchiAtom (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) : ℕ → qbar := conjBchiBar N χ

/-- Every coordinate of the base atom is an algebraic integer. -/
theorem AchiAtom_integralAtom (U N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) :
    IntegralAtom (AchiAtom U N χ) := fun r => AchiBar_isIntegral U N χ r

/-- Every coordinate of the reflected-prime atom is an algebraic integer. -/
theorem BchiAtom_integralAtom (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) :
    IntegralAtom (BchiAtom N χ) := fun s => BchiBar_isIntegral N χ s

/-- Every coordinate of the conjugated reflected-prime atom is an algebraic integer. -/
theorem conjBchiAtom_integralAtom (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) :
    IntegralAtom (conjBchiAtom N χ) := fun s => conjBchiBar_isIntegral N χ s

/-- **MA2 §4, uniform all-conjugates house bound.** The base atom `r ↦ A_χ(r)` satisfies the
framework's all-conjugate house bound `2^B` as soon as `2^B` dominates the weight sum
`Σ_{m ≤ N} |a_m|`.  The hypothesis is independent of `χ`, `r` and `σ`. -/
theorem AchiAtom_allConjugateHouse {U N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {B : ℝ}
    (hB : (∑ m ∈ Finset.range (N + 1), |truncatedMoebius U m|) ≤ (2 : ℝ) ^ B) :
    AllConjugateHouse B (AchiAtom U N χ) := by
  intro σ r
  calc
    ‖σ (AchiAtom U N χ r)‖
        ≤ ∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r), |truncatedMoebius U p.1| :=
      norm_map_AchiBar_le U N χ r σ
    _ ≤ ∑ m ∈ Finset.range (N + 1), |truncatedMoebius U m| := achiFiber_sum_le U N r
    _ ≤ (2 : ℝ) ^ B := hB

/-- The reflected-prime atom `s ↦ B_χ(s)` satisfies every all-conjugate house bound `2^B` with
`2^B ≥ 1`, in particular `B = 0`. -/
theorem BchiAtom_allConjugateHouse {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {B : ℝ}
    (hB : (1 : ℝ) ≤ (2 : ℝ) ^ B) :
    AllConjugateHouse B (BchiAtom N χ) := by
  intro σ s
  exact (norm_map_BchiBar_le_one N χ s σ).trans hB

/-- The conjugated reflected-prime atom `s ↦ conj B_χ(s)` satisfies every all-conjugate house bound
`2^B` with `2^B ≥ 1`, in particular `B = 0`. -/
theorem conjBchiAtom_allConjugateHouse {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {B : ℝ}
    (hB : (1 : ℝ) ≤ (2 : ℝ) ^ B) :
    AllConjugateHouse B (conjBchiAtom N χ) := by
  intro σ s
  exact (norm_map_conjBchiBar_le_one N χ s σ).trans hB

/-- `2^(2·log₂ N) = N²` for `N ≥ 1`. -/
lemma two_rpow_two_logb {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℝ) ^ (2 * Real.logb 2 (N : ℝ)) = (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcomm : 2 * Real.logb 2 (N : ℝ) = Real.logb 2 (N : ℝ) * 2 := mul_comm _ _
  rw [hcomm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hNpos,
    Real.rpow_two]

/-- **MA2 §4, `B = O(log N)` after normalization.** For every `N ≥ 1`, every cutoff `U` and every
character `χ` modulo `N`, the base atom satisfies the all-conjugate house bound with

```text
B = 2·log₂ N,
```

uniformly in `χ`, `r` and `σ`. -/
theorem AchiAtom_allConjugateHouse_two_logb {U N : ℕ} [NeZero N] (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ N) :
    AllConjugateHouse (2 * Real.logb 2 (N : ℝ)) (AchiAtom U N χ) := by
  apply AchiAtom_allConjugateHouse
  rw [two_rpow_two_logb hN]
  have hw := weightSum_le U N
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hNN : (N : ℝ) * 1 ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hN1 hN0
  have hsq : (N : ℝ) * (N + 1) / 2 ≤ (N : ℝ) ^ 2 := by rw [sq]; linarith
  exact hw.trans hsq

/-- **The MA2 §4 house package.** With the common parameter `B = 2·log₂ N`, all three character
atoms — the base atom `r ↦ A_χ(r)`, the reflected-prime atom `s ↦ B_χ(s)` and its conjugate
`s ↦ conj B_χ(s)` — satisfy the framework's all-conjugate house bound, uniformly in `χ` and `σ`. -/
theorem charFormat_allConjugateHouse_two_logb {U N : ℕ} [NeZero N] (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ N) :
    AllConjugateHouse (2 * Real.logb 2 (N : ℝ)) (AchiAtom U N χ) ∧
    AllConjugateHouse (2 * Real.logb 2 (N : ℝ)) (BchiAtom N χ) ∧
    AllConjugateHouse (2 * Real.logb 2 (N : ℝ)) (conjBchiAtom N χ) := by
  refine ⟨AchiAtom_allConjugateHouse_two_logb hN χ, ?_, ?_⟩
  · apply BchiAtom_allConjugateHouse
    rw [two_rpow_two_logb hN]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have h11 : (1 : ℝ) * 1 ≤ (N : ℝ) * (N : ℝ) := mul_le_mul hN1 hN1 zero_le_one hN0
    rw [sq]
    linarith
  · apply conjBchiAtom_allConjugateHouse
    rw [two_rpow_two_logb hN]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have h11 : (1 : ℝ) * 1 ≤ (N : ℝ) * (N : ℝ) := mul_le_mul hN1 hN1 zero_le_one hN0
    rw [sq]
    linarith

/-! ## 8. The joint (character, index) format and the `SourceCheap` packaging -/

/-- The joint base atom of the repaired character format, indexed by `(χ, r)`:
`a(χ, r) = A_χ(r)`. -/
def charBaseAtom (U N : ℕ) [NeZero N] : DirichletCharacter ℂ N × ℕ → qbar :=
  fun i => AchiBar U N i.1 i.2

/-- The joint direction atom of the repaired character format, indexed by `(χ, s)`:
`b(χ, s) = conj B_χ(s)`. -/
def charDirAtom (N : ℕ) [NeZero N] : DirichletCharacter ℂ N × ℕ → qbar :=
  fun i => conjBchiBar N i.1 i.2

/-- **The MA2 §4 format-level statement.** Every coordinate of the joint base atom has house at most
`N²` under every embedding, with `B = 2·log₂ N`, uniformly over the whole character alphabet. -/
theorem charBaseAtom_allConjugateHouse {U N : ℕ} [NeZero N] (hN : 1 ≤ N) :
    AllConjugateHouse (2 * Real.logb 2 (N : ℝ)) (charBaseAtom U N) := by
  intro σ i
  exact (charFormat_allConjugateHouse_two_logb (U := U) hN i.1).1 σ i.2

/-- The same statement for the joint direction atom. -/
theorem charDirAtom_allConjugateHouse {N : ℕ} [NeZero N] (hN : 1 ≤ N) :
    AllConjugateHouse (2 * Real.logb 2 (N : ℝ)) (charDirAtom N) := by
  intro σ i
  exact (charFormat_allConjugateHouse_two_logb (U := 1) hN i.1).2.2 σ i.2

/-- Both joints are integral atoms. -/
theorem charBaseAtom_integralAtom (U N : ℕ) [NeZero N] :
    IntegralAtom (charBaseAtom U N) := fun i => AchiBar_isIntegral U N i.1 i.2

theorem charDirAtom_integralAtom (N : ℕ) [NeZero N] :
    IntegralAtom (charDirAtom N) := fun i => conjBchiBar_isIntegral N i.1 i.2

/-- **What the closed node buys.** With the house bound discharged, the base leg of the repaired
character format is a `SourceCheap` atom for *any* `TP` predicate it satisfies: integrality and the
all-conjugate house bound are no longer hypotheses. -/
theorem AchiAtom_sourceCheap {U N : ℕ} [NeZero N] (hN : 1 ≤ N) (χ : DirichletCharacter ℂ N)
    (TP : (ℕ → qbar) → Prop) (hTP : TP (AchiAtom U N χ)) :
    SourceCheap (2 * Real.logb 2 (N : ℝ)) TP (AchiAtom U N χ) :=
  ⟨AchiAtom_integralAtom U N χ, AchiAtom_allConjugateHouse_two_logb hN χ, hTP⟩

/-- The same packaging for the direction leg. -/
theorem conjBchiAtom_sourceCheap {N : ℕ} [NeZero N] (hN : 1 ≤ N) (χ : DirichletCharacter ℂ N)
    (TP : (ℕ → qbar) → Prop) (hTP : TP (conjBchiAtom N χ)) :
    SourceCheap (2 * Real.logb 2 (N : ℝ)) TP (conjBchiAtom N χ) :=
  ⟨conjBchiAtom_integralAtom N χ, (charFormat_allConjugateHouse_two_logb (U := 1) hN χ).2.2, hTP⟩

/-! ## 9. The split (signed divisor) format: house at most one per coordinate -/

/-- Index type of the split format: a Type-II pair `(m, n) ∈ typeIIPairs U N` together with a
divisor `d | m`, `d > U`.  This is the "larger format" of MA2 §4. -/
abbrev SplitIndex (U N : ℕ) : Type :=
  Σ p : {p : ℕ × ℕ // p ∈ typeIIPairs U N},
    {d : ℕ // d ∈ p.1.1.divisors.filter (fun d => U < d)}

/-- The split base atom: at index `⟨(m, n), d⟩` the coordinate is `μ(d)·χ(m n)`. -/
def splitBaseAtom (U N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) : SplitIndex U N → qbar :=
  fun i => (ArithmeticFunction.moebius i.2.1 : qbar) *
    charVal N χ ((i.1.1.1 * i.1.1.2 : ℕ) : ZMod N)

/-- The cardinality of the split format: one index per Type-II pair and per divisor `d | m`,
`d > U`.  This is the format cost of the split encoding. -/
theorem card_splitIndex (U N : ℕ) :
    Fintype.card (SplitIndex U N) =
      ∑ p ∈ typeIIPairs U N, (p.1.divisors.filter (fun d => U < d)).card := by
  have h : Fintype.card (SplitIndex U N) =
      ∑ i ∈ (typeIIPairs U N).attach, (i.1.1.divisors.filter (fun d => U < d)).card := by
    simp [SplitIndex]
  rw [h]
  exact Finset.sum_attach (typeIIPairs U N)
    (fun p : ℕ × ℕ => (p.1.divisors.filter (fun d => U < d)).card)

/-- Every coordinate of the split atom is an algebraic integer. -/
theorem splitBaseAtom_integralAtom (U N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) :
    IntegralAtom (splitBaseAtom U N χ) := by
  intro i
  apply IsIntegral.mul
  · exact isIntegral_intCast (ArithmeticFunction.moebius i.2.1)
  · exact charVal_isIntegral N χ ((i.1.1.1 * i.1.1.2 : ℕ) : ZMod N)

/-- **MA2 §4, split format.** Every coordinate `μ(d)·χ(m n)` of the split atom has house at most
one, i.e. the split atom satisfies the all-conjugate house bound with `B = 0`. -/
theorem splitBaseAtom_allConjugateHouse (U N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) :
    AllConjugateHouse 0 (splitBaseAtom U N χ) := by
  intro σ i
  simp only [splitBaseAtom, map_mul, map_intCast, norm_mul, Complex.norm_intCast]
  have hμ : |(ArithmeticFunction.moebius i.2.1 : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc
    |(ArithmeticFunction.moebius i.2.1 : ℝ)| *
        ‖σ (charVal N χ ((i.1.1.1 * i.1.1.2 : ℕ) : ZMod N))‖
        ≤ 1 * 1 := mul_le_mul hμ
          (norm_map_charVal_le_one N χ ((i.1.1.1 * i.1.1.2 : ℕ) : ZMod N) σ)
          (norm_nonneg _) zero_le_one
    _ = (2 : ℝ) ^ (0 : ℝ) := by norm_num

/-- The split format sums back to the MA2 §3 component: the coordinates `μ(d)·χ(mn)` over
`d | m`, `d > U` add up to `A_χ(r)`. -/
theorem AchiBar_eq_sum_splitBaseAtom (U N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (r : ℕ) :
    AchiBar U N χ r =
      ∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r),
        ∑ d ∈ p.1.divisors.filter (fun d => U < d),
          (ArithmeticFunction.moebius d : qbar) * charVal N χ ((p.1 * p.2 : ℕ) : ZMod N) := by
  unfold AchiBar truncMoebiusInt
  apply Finset.sum_congr rfl
  intro p _
  rw [Int.cast_sum, Finset.sum_mul]

end

end B1B1Port.MA2House
