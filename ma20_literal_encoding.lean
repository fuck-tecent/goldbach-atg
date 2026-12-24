import Mathlib
import ma10_bridge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Defs

/-!
# MA20 Item 159: explicit Graded encoding of the literal character atom

This file gives the elementary first deliverable of `pressure-literal-encoding`:

* `literalCharArray U N : Graded ℂ (Option (DirichletCharacter ℂ N)) Unit Unit`
  encodes the MA10 literal character atom
  `I = Chars(N) ⊕ {1}`, `a(χ) = D_χ`, `a(1) = 1`, `b(χ) = conj P_χ`, `b(1) = 0`
  as a graded array.
* `baseDeg` and `dirDeg` are the two degree atoms corresponding respectively to the
  base side and the direction side.  The coefficient at label `l` and degree
  `baseDeg` is `bridgeA U N l` (`D_χ` or `1`), and at `dirDeg` is `bridgeB N l`
  (`conj P_χ` or `0`); every other degree coordinate has coefficient `0`.
* `literalCharArray_support_iff` and `literalCharArray_sector_iff` give the exact
  coefficient support and the exact nonzero-sector support.

The placements `row`/`tap` are put at the origin and the additive score is zero:
this is the bare encoding and its sector support.  Choosing the absolute value,
the score, and computing the resulting rate/pressure are the separate items
`pressure-absolute-value` and `pressure-literal-rate`.

No ATG Condition 1, house, integrality, or Type-II estimate is claimed.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
open B1B1Port.MA10

namespace B1B1Port.MA20

noncomputable section

/-- The literal atom index `Chars(N) ⊕ {1}`, written as `Option` of the character
type (`none` is the unit coordinate `1`). -/
abbrev CharAtomIdx (N : ℕ) := Option (DirichletCharacter ℂ N)

/-- Base-side degree atom. -/
def baseDeg : Deg Unit Unit :=
  (Finsupp.single () 1, 0)

/-- Direction-side degree atom. -/
def dirDeg : Deg Unit Unit :=
  (0, Finsupp.single () 1)

lemma baseDeg_ne_dirDeg : baseDeg ≠ dirDeg := by
  intro h
  have h1 := congrArg (fun d : Deg Unit Unit => d.1 ()) h
  simp [baseDeg, dirDeg] at h1

lemma dirDeg_ne_baseDeg : dirDeg ≠ baseDeg := fun h => baseDeg_ne_dirDeg h.symm

/-- The explicit graded array for the literal character atom.

The label type is the atom index `I = Chars(N) ⊕ {1}`; the two degree axes are
both one-dimensional, with `baseDeg = (e, 0)` and `dirDeg = (0, e)` separating
the base side `D_χ` (and `1` at the unit index) from the direction side
`conj P_χ` (and `0` at the unit index). -/
def literalCharArray (U N : ℕ) : Graded ℂ (CharAtomIdx N) Unit Unit where
  label := ⊥
  row := fun _ => (0 : Plane)
  tap := fun _ => (0 : Plane)
  score := 0
  coeff l d :=
    if d = baseDeg then bridgeA U N l
    else if d = dirDeg then bridgeB N l
    else 0

@[simp] lemma literalCharArray_base (U N : ℕ) (l : CharAtomIdx N) :
    (literalCharArray U N).coeff l baseDeg = bridgeA U N l := by
  simp [literalCharArray]

@[simp] lemma literalCharArray_dir (U N : ℕ) (l : CharAtomIdx N) :
    (literalCharArray U N).coeff l dirDeg = bridgeB N l := by
  simp [literalCharArray, dirDeg_ne_baseDeg]

/-- Exact coefficient support of the literal graded array. -/
theorem literalCharArray_support_iff (U N : ℕ) (l : CharAtomIdx N)
    (d : Deg Unit Unit) :
    (literalCharArray U N).coeff l d ≠ 0 ↔
      (d = baseDeg ∧ bridgeA U N l ≠ 0) ∨
      (d = dirDeg ∧ bridgeB N l ≠ 0) := by
  unfold literalCharArray
  by_cases hb : d = baseDeg
  · rw [hb]
    simp [baseDeg_ne_dirDeg]
  · by_cases hd : d = dirDeg
    · rw [hd]
      simp [dirDeg_ne_baseDeg]
    · simp [hb, hd]

/-- Exact nonzero-sector support: a sector is nonzero exactly when every copy uses
one of the two allowed degree atoms and the corresponding coefficient at its label
is nonzero. -/
theorem literalCharArray_sector_iff (U N n : ℕ) (d : Deg Unit Unit)
    (z : (Fin n → CharAtomIdx N) × Word n d) :
    (literalCharArray U N).sector n d z ≠ 0 ↔
      ∀ i : Fin n,
        ((z.2 i = baseDeg ∧ bridgeA U N (z.1 i) ≠ 0) ∨
         (z.2 i = dirDeg ∧ bridgeB N (z.1 i) ≠ 0)) := by
  change (∏ i : Fin n,
    (literalCharArray U N).coeff (z.1 i) (z.2 i)) ≠ 0 ↔ _
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro i
  rw [literalCharArray_support_iff]

/-- The explicit sector value in terms of the two MA10 coefficient vectors. -/
theorem literalCharArray_sector_apply (U N n : ℕ) (d : Deg Unit Unit)
    (z : (Fin n → CharAtomIdx N) × Word n d) :
    (literalCharArray U N).sector n d z =
      ∏ i : Fin n,
        (if z.2 i = baseDeg then bridgeA U N (z.1 i)
         else if z.2 i = dirDeg then bridgeB N (z.1 i) else 0) := by
  rfl

/-- Any nonzero sector has total degree consisting only of the two allowed degree
atoms: the row degree counts the base-side copies and the tap degree counts the
direction-side copies, with total `n`. -/
theorem literalCharArray_sector_degree_sum
    {U N n : ℕ} {d : Deg Unit Unit}
    {z : (Fin n → CharAtomIdx N) × Word n d}
    (hz : (literalCharArray U N).sector n d z ≠ 0) :
    d.1 () + d.2 () = n := by
  have hsupp := (literalCharArray_sector_iff U N n d z).mp hz
  have hsum : d = ∑ i, z.2 i := (z.2.sum_eq).symm
  have hcoord : ∀ i : Fin n, (z.2 i).1 () + (z.2 i).2 () = 1 := by
    intro i
    rcases hsupp i with ⟨hb, _⟩ | ⟨hd, _⟩
    · rw [hb]; simp [baseDeg]
    · rw [hd]; simp [dirDeg]
  have htotal := congrArg (fun x : Deg Unit Unit => x.1 () + x.2 ()) hsum
  calc
    d.1 () + d.2 () =
        (∑ i : Fin n, z.2 i).1 () + (∑ i : Fin n, z.2 i).2 () := htotal
    _ = (∑ i : Fin n, (z.2 i).1) () + (∑ i : Fin n, (z.2 i).2) () := by
      simp only [Prod.fst_sum, Prod.snd_sum]
    _ = ∑ i : Fin n, ((z.2 i).1 () + (z.2 i).2 ()) := by
      simp only [Finsupp.finsetSum_apply, Finset.sum_add_distrib]
    _ = ∑ _i : Fin n, 1 := by
      apply Finset.sum_congr rfl
      intro i _
      exact hcoord i
    _ = n := by simp

end

end B1B1Port.MA20
