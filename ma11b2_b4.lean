import Mathlib
import atg_type_ii
import ma4_root_degree
import ma8_n2_budget
import ma10_bridge
import ma11b_grid_threshold

/-!
# MA11-B2 and MA11-B4: source instantiation and character growth/composition

This file formalizes the bookkeeping and conditional composition from `ATG.md` MA11.2.1:

## MA11-B2 — exact instantiation of the source assembler

The source assembler is modelled over `qbar`-valued atoms with

* integrality in every coordinate;
* an all-conjugate house bound `‖σ(T i)‖ ≤ 2^B`;
* abstract `TP` conditions for the base and direction loci (after any prescribed lift).

The canonical complex image is the embedding `qbar → ℂ`. Passing to this image commutes
with `splitPower` and `splitDot`, converts the house bound `2^B` to the natural-log house
`B·log 2`, and gives exact forward transfer from the source conclusion to `AssemblerHolds`
on the complex-image cheap loci. This is only a forward transfer: an upper house bound on
members of a locus does not supply the reverse grid containment needed by MA11-B3.

The zero algebraic atom is integral, satisfies every house bound, and is cheap whenever
the zero tensor is TP-cheap (also after a generic entry/Laurent lift).

## MA11-B4 — character house growth and composition

This file records the two conditional growth routes and the family composition:

* the cardinality premise `card I ≤ 2^B` gives `B ≥ log₂(card I)`, hence on the character
  format `B ≥ log₂(φ(N)+1)`;
* if the cheap base locus contains the powers of two up to house `2^B`, then the grid
  obstruction forces `B < n` at every exact assembler copy number, without using the
  direction principal entry;
* combining `norm_Pchi_one_ge` with a direction house bound gives the principal-entry
  lower bound `log(N/2) ≤ e^H` (the existing `character_format_copy_gt_logb_log` supplies
  the resulting `n > log₂ log(N/2)` statement);
* if the cheap base loci contain grids whose sides tend to infinity and the direction loci
  are nonempty, then any copy numbers satisfying `AssemblerHolds` tend to infinity.

The TP-containment hypothesis (MA11-B3) remains an explicit hypothesis throughout; no
Type-II estimate or unconditional disproof for the character assembler is claimed.
-/

namespace B1B1Port.MA11B

open scoped BigOperators
open Filter
open B1B1Port.MA4 B1B1Port.MA10

noncomputable section

/-! ## MA11-B2: exact source instantiation -/

/-- Integrality of every coordinate of a `qbar`-valued atom. -/
def IntegralAtom {I : Type} (a : I → qbar) : Prop :=
  ∀ i, IsIntegral ℤ (a i)

/-- The natural-log house corresponding to the source house `2^B`. -/
def naturalLogHouse (B : ℝ) : ℝ := B * Real.log 2

/-- All-conjugate house bound `‖σ(a i)‖ ≤ 2^B` for every embedding `σ : qbar →+* ℂ`. -/
def AllConjugateHouse {I : Type} (B : ℝ) (a : I → qbar) : Prop :=
  ∀ σ : qbar →+* ℂ, ∀ i, ‖σ (a i)‖ ≤ (2 : ℝ) ^ B

/-- Canonical complex image of a `qbar`-valued atom. -/
def complexImage {I : Type} (a : I → qbar) : I → ℂ :=
  fun i => algebraMap qbar ℂ (a i)

/-- Image of a set of `qbar`-valued atoms under the canonical embedding. -/
def complexImageSet {I : Type} (S : Set (I → qbar)) : Set (I → ℂ) :=
  {a | ∃ x ∈ S, complexImage x = a}

/-- A source cheap atom: integral coordinates, all-conjugate house bound, and the abstract
TP condition at the chosen price/lift. -/
def SourceCheap {I : Type} (B : ℝ) (TP : (I → qbar) → Prop) (a : I → qbar) : Prop :=
  IntegralAtom a ∧ AllConjugateHouse B a ∧ TP a

/-- The source assembler conclusion over `qbar`-valued atoms. -/
def SourceAssemblerHolds (I : Type) [Fintype I] (n : ℕ) (θ C B : ℝ) (Y : I → ℤ)
    (TPbase TPdir : (I → qbar) → Prop) : Prop :=
  ∃ f : (Fin n → I) → ℤ,
    (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (C * n)) ∧
    splitDot f 0 (fun i => (Y i : qbar)) (fun i => (Y i : qbar)) ≠ 0 ∧
    ∀ a b : I → qbar, SourceCheap B TPbase a → SourceCheap B TPdir b →
      PairVanishes f θ a b

lemma two_rpow_eq_exp_naturalLogHouse (B : ℝ) :
    (2 : ℝ) ^ B = Real.exp (naturalLogHouse B) := by
  rw [naturalLogHouse, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- The all-conjugate house bound implies the canonical complex coordinate bound
`‖complexImage a i‖ ≤ exp (B log 2)`. -/
lemma AllConjugateHouse.complex_bound {I : Type} {B : ℝ} {a : I → qbar}
    (h : AllConjugateHouse B a) :
    ∀ i, ‖complexImage a i‖ ≤ Real.exp (naturalLogHouse B) := by
  intro i
  have h0 := h (algebraMap qbar ℂ) i
  rw [two_rpow_eq_exp_naturalLogHouse] at h0
  simpa [complexImage] using h0

/-- House conversion to any natural-log house `H ≥ B log 2`. -/
lemma AllConjugateHouse.to_exp {I : Type} {B H : ℝ} {a : I → qbar}
    (h : AllConjugateHouse B a) (hH : naturalLogHouse B ≤ H) :
    ∀ i, ‖complexImage a i‖ ≤ Real.exp H := by
  intro i
  exact le_trans (h.complex_bound i) (Real.exp_le_exp.mpr hH)

/-- A ring hom commutes with `splitPower`. -/
lemma map_splitPower {I R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    φ (splitPower n j a b i) =
      splitPower n j (fun k => φ (a k)) (fun k => φ (b k)) i := by
  rw [splitPower_sum, splitPower_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp [map_mul, map_prod]

/-- A ring hom commutes with `splitDot`. -/
lemma map_splitDot {I R S : Type} [Fintype I] [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    φ (splitDot f j a b) =
      splitDot f j (fun i => φ (a i)) (fun i => φ (b i)) := by
  unfold splitDot
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_intCast, map_splitPower]

/-- The canonical complex image map is injective. -/
lemma complexImage_injective {I : Type} : Function.Injective (@complexImage I) := by
  intro a b h
  funext i
  exact (algebraMap qbar ℂ).injective (congrFun h i)

/-- **MA11-B2 forward instantiation.** A source assembler conclusion over `qbar` atoms
transfers to `AssemblerHolds` on the canonical complex-image cheap loci. -/
theorem sourceAssemblerHolds_to_AssemblerHolds {I : Type} [Fintype I] {n : ℕ}
    {θ C B : ℝ} {Y : I → ℤ} {TPbase TPdir : (I → qbar) → Prop}
    (h : SourceAssemblerHolds I n θ C B Y TPbase TPdir) :
    AssemblerHolds I n θ C Y
      (complexImageSet {a | SourceCheap B TPbase a})
      (complexImageSet {b | SourceCheap B TPdir b}) := by
  obtain ⟨f, hheight, hne, hvan⟩ := h
  refine ⟨f, hheight, ?_, ?_⟩
  · intro hzero
    have hmap := map_splitDot (algebraMap qbar ℂ) (I := I) (R := qbar) (S := ℂ)
      (n := n) f 0 (fun i => (Y i : qbar)) (fun i => (Y i : qbar))
    have himg : (fun i => algebraMap qbar ℂ ((Y i : qbar))) =
        (fun i => (Y i : ℂ)) := by
      funext i
      simp
    rw [himg] at hmap
    have h0 : algebraMap qbar ℂ
        (splitDot f 0 (fun i => (Y i : qbar)) (fun i => (Y i : qbar))) = 0 := by
      rw [hmap]
      exact hzero
    exact hne ((algebraMap qbar ℂ).injective (by simpa using h0))
  · intro a ha b hb
    rcases ha with ⟨aq, hAq, rfl⟩
    rcases hb with ⟨bq, hBq, rfl⟩
    intro j hj
    have h0 := hvan aq bq hAq hBq j hj
    have hmap := map_splitDot (algebraMap qbar ℂ) (I := I) (R := qbar) (S := ℂ)
      (n := n) f j aq bq
    calc
      splitDot f j (complexImage aq) (complexImage bq)
          = algebraMap qbar ℂ (splitDot f j aq bq) := hmap.symm
      _ = algebraMap qbar ℂ 0 := by rw [h0]
      _ = 0 := map_zero _

/-- The zero algebraic atom is integral. -/
lemma zero_integralAtom {I : Type} : IntegralAtom (0 : I → qbar) := by
  intro i
  simpa using (isIntegral_zero : IsIntegral ℤ (0 : qbar))

/-- The zero algebraic atom satisfies every all-conjugate house bound `2^B`. -/
lemma zero_allConjugateHouse {I : Type} (B : ℝ) :
    AllConjugateHouse B (0 : I → qbar) := by
  intro σ i
  have hpos : 0 < (2 : ℝ) ^ B := Real.rpow_pos_of_pos (by norm_num) B
  change ‖σ (0 : qbar)‖ ≤ (2 : ℝ) ^ B
  rw [map_zero, norm_zero]
  exact le_of_lt hpos

/-- The zero algebraic atom is a source cheap atom whenever the zero tensor is cheap at
the chosen price/lift. This applies equally after any entry or Laurent lift. -/
lemma sourceCheap_zero {I : Type} {B : ℝ} {TP : (I → qbar) → Prop}
    (hTP0 : TP (0 : I → qbar)) :
    SourceCheap B TP (0 : I → qbar) :=
  ⟨zero_integralAtom, zero_allConjugateHouse B, hTP0⟩

/-- Zero-atom cheapness together with an arbitrary extra lift/entry predicate. -/
lemma sourceCheap_zero_with_extra {I L : Type} {B : ℝ} {TP : (I → qbar) → Prop}
    {Extra : (I → qbar) → L → Prop} (hTP0 : TP (0 : I → qbar)) (l : L)
    (hExtra : Extra (0 : I → qbar) l) :
    SourceCheap B TP (0 : I → qbar) ∧ Extra (0 : I → qbar) l :=
  ⟨sourceCheap_zero hTP0, hExtra⟩

/-! ## MA11-B4: character growth and conditional composition -/

/-- Cardinality premise `card I ≤ 2^B` implies `log₂(card I) ≤ B`. -/
lemma card_le_two_pow_logb_le {α : Type} [Fintype α] {B : ℝ}
    (hpos : 0 < Fintype.card α) (h : (Fintype.card α : ℝ) ≤ (2 : ℝ) ^ B) :
    Real.logb 2 (Fintype.card α : ℝ) ≤ B := by
  have hx : 0 < (Fintype.card α : ℝ) := by exact_mod_cast hpos
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hx]
  exact h

/-- **Stronger growth route (conditional on grid containment).** If the cheap base locus
contains all powers of two of house at most `2^B`, then every exact assembler copy number
satisfies `B < n`. -/
theorem copy_gt_of_two_pow_house_grid {I : Type} [Fintype I] [DecidableEq I]
    {n : ℕ} {θ C B : ℝ} {Y : I → ℤ} {A Dir : Set (I → ℂ)}
    (hθ : 0 ≤ θ) (hDir : Dir.Nonempty)
    (hgrid : ∀ x : I → ℕ, (∀ i, (x i : ℝ) ≤ B) →
      (fun i => ((2 : ℂ) ^ (x i))) ∈ A)
    (hholds : AssemblerHolds I n θ C Y A Dir) :
    B < (n : ℝ) := by
  by_contra hle
  have hnB : (n : ℝ) ≤ B := le_of_not_gt hle
  refine not_assemblerHolds_of_geom_grid I n n (le_refl n) ?_ hθ hDir hholds
  intro x hx
  apply hgrid x
  intro i
  have hxi : x i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hx i))
  exact le_trans (by exact_mod_cast hxi) hnB

/-- On the character format `I = Option (DirichletCharacter ℂ N)`, the cardinality is
`φ(N) + 1`. -/
lemma character_format_card_eq (N : ℕ) [Fact (1 < N)] :
    Fintype.card (Option (DirichletCharacter ℂ N)) = N.totient + 1 := by
  rw [Fintype.card_option, B1B1Port.MA8.card_dirichletCharacter N]

/-- The `card I ≤ 2^B` premise forces `B ≥ log₂(φ(N)+1)` on the character format. -/
theorem character_format_card_logb_le {N : ℕ} [Fact (1 < N)] {B : ℝ}
    (hcard : ((Fintype.card (Option (DirichletCharacter ℂ N)) : ℕ) : ℝ) ≤ (2 : ℝ) ^ B) :
    Real.logb 2 ((N.totient + 1 : ℕ) : ℝ) ≤ B := by
  have hpos : 0 < Fintype.card (Option (DirichletCharacter ℂ N)) :=
    Fintype.card_pos_iff.mpr ⟨none⟩
  have h := card_le_two_pow_logb_le hpos hcard
  rwa [character_format_card_eq N] at h

/-- **MA11-B4 stronger character growth (conditional on grid containment).** If the cheap
base locus contains the powers of two up to house `2^B` and the cardinality premise holds,
then every exact character-format copy number satisfies
`log₂(φ(N)+1) < n`. -/
theorem character_format_copy_gt_card_logb {N n : ℕ} (hN : 4 ≤ N)
    {θ C B : ℝ} {Y : Option (DirichletCharacter ℂ N) → ℤ}
    {A Dir : Set (Option (DirichletCharacter ℂ N) → ℂ)}
    (hθ : 0 ≤ θ) (hDir : Dir.Nonempty)
    (hgrid : ∀ x : Option (DirichletCharacter ℂ N) → ℕ,
      (∀ i, (x i : ℝ) ≤ B) → (fun i => ((2 : ℂ) ^ (x i))) ∈ A)
    (hcard : ((Fintype.card (Option (DirichletCharacter ℂ N)) : ℕ) : ℝ) ≤ (2 : ℝ) ^ B)
    (hholds : AssemblerHolds (Option (DirichletCharacter ℂ N)) n θ C Y A Dir) :
    Real.logb 2 ((N.totient + 1 : ℕ) : ℝ) < (n : ℝ) := by
  have : Fact (1 < N) := ⟨by omega⟩
  have hBlt : B < (n : ℝ) :=
    copy_gt_of_two_pow_house_grid hθ hDir hgrid hholds
  have hlogb : Real.logb 2 ((N.totient + 1 : ℕ) : ℝ) ≤ B :=
    character_format_card_logb_le hcard
  exact lt_of_le_of_lt hlogb hBlt

/-- The principal-character direction entry lower bound from MA11.2/MA11-B4:
`log(N/2) ≤ e^H` whenever the direction leg fits in the natural-log house bound `e^H`. -/
lemma principal_direction_house_ge {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) {H : ℝ}
    (hb : ∀ χ : DirichletCharacter ℂ N, ‖Pchi N χ‖ ≤ Real.exp H) :
    Real.log (N / 2 : ℝ) ≤ Real.exp H :=
  le_trans (norm_Pchi_one_ge hN hEven) (hb 1)

/-- **MA11-B4 direction growth composition.** With a shared direction house `e^H`, grid
containment at that house, and nonempty direction locus, exact assembler copy numbers satisfy
`n > log₂ log(N/2)`. -/
theorem character_format_copy_gt_logb_log_composed {N n : ℕ} (hN : 4 ≤ N) (hEven : Even N)
    {θ C H : ℝ} {Y : Option (DirichletCharacter ℂ N) → ℤ}
    {A Dir : Set (Option (DirichletCharacter ℂ N) → ℂ)}
    (hθ : 0 ≤ θ) (hDir : Dir.Nonempty) (hH : 0 ≤ H)
    (hb : ∀ χ : DirichletCharacter ℂ N, ‖Pchi N χ‖ ≤ Real.exp H)
    (hgrid : ∀ x : Option (DirichletCharacter ℂ N) → ℕ,
      (∀ i, (2 : ℝ) ^ (x i) ≤ Real.exp H) → (fun i => ((2 : ℂ) ^ (x i))) ∈ A)
    (hholds : AssemblerHolds (Option (DirichletCharacter ℂ N)) n θ C Y A Dir) :
    Real.logb 2 (Real.log (N / 2 : ℝ)) < (n : ℝ) := by
  exact character_format_copy_gt_logb_log hN hEven hθ hDir hH hb hgrid hholds

/-- **MA11-B4 conditional family statement.** If the cheap base loci contain growing grids
with side `W N → ∞`, the direction loci are nonempty, and `AssemblerHolds` holds at copy
number `n N`, then `n N → ∞`. -/
theorem conditional_copy_unbounded_of_growing_grids
    (I : ℕ → Type) [∀ N, Fintype (I N)] [∀ N, DecidableEq (I N)]
    {θ C : ℝ} (Y : ∀ N, I N → ℤ) (A Dir : ∀ N, Set (I N → ℂ))
    (S : ∀ N, (I N) → Finset ℂ) (W n : ℕ → ℕ)
    (hW : Tendsto (fun N => (W N : ℝ)) atTop atTop)
    (hcard : ∀ N i, W N + 1 ≤ (S N i).card)
    (hA : ∀ N, ∀ x : I N → ℂ, (∀ i, x i ∈ S N i) → x ∈ A N)
    (hθ : 0 ≤ θ) (hDir : ∀ N, (Dir N).Nonempty)
    (hholds : ∀ N, AssemblerHolds (I N) (n N) θ C (Y N) (A N) (Dir N)) :
    Tendsto (fun N => (n N : ℝ)) atTop atTop := by
  have hgt : ∀ N, W N < n N := by
    intro N
    by_contra h
    have hnW : n N ≤ W N := not_lt.mp h
    have hc : ∀ i, n N + 1 ≤ (S N i).card := fun i =>
      le_trans (Nat.succ_le_succ hnW) (hcard N i)
    exact not_assemblerHolds_of_grid (S N) hc (hA N) hθ (hDir N) (hholds N)
  exact Filter.tendsto_atTop_mono
    (fun N => by exact_mod_cast (le_of_lt (hgt N))) hW

/-- The box-grid version of the conditional family statement. -/
theorem conditional_copy_unbounded_of_growing_boxes
    (I : ℕ → Type) [∀ N, Fintype (I N)] [∀ N, DecidableEq (I N)]
    {θ C : ℝ} (Y : ∀ N, I N → ℤ) (A Dir : ∀ N, Set (I N → ℂ))
    (W n : ℕ → ℕ)
    (hW : Tendsto (fun N => (W N : ℝ)) atTop atTop)
    (hbox : ∀ N, ∀ x : I N → ℕ, (∀ i, x i ∈ Finset.range (W N + 1)) →
      (fun i => (x i : ℂ)) ∈ A N)
    (hθ : 0 ≤ θ) (hDir : ∀ N, (Dir N).Nonempty)
    (hholds : ∀ N, AssemblerHolds (I N) (n N) θ C (Y N) (A N) (Dir N)) :
    Tendsto (fun N => (n N : ℝ)) atTop atTop := by
  have hgt : ∀ N, W N < n N := by
    intro N
    by_contra h
    have hnW : n N ≤ W N := not_lt.mp h
    exact not_assemblerHolds_of_box (I N) (n N) (W N) hnW (hbox N) hθ (hDir N) (hholds N)
  exact Filter.tendsto_atTop_mono
    (fun N => by exact_mod_cast (le_of_lt (hgt N))) hW

end

end B1B1Port.MA11B
