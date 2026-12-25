import Mathlib
import ma10_bridge
import ma20_literal_encoding
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Rate

/-!
# MA21 Item 162: the Item 161 floor holds for every price and every absolute value

`PROBLEM-162.md` §3.4 (2) records a boundary fact that constrains every candidate solution of
Item 162 and that was **not** machine-checked in the repository:

> The bare array cannot have negative pressure for *any* price and *any* absolute value. The
> one-copy sector at the unit label has value `1`, and `entry_le_cost` gives
> `cost ≥ logBot (v 1) = 0`; with zero score, `rate ≥ 0`, hence `pressure ≥ 0`.

This file proves it, in the more general form `pressure_nonneg_of_coeff_eq_one`: a zero-score
array that has a coefficient equal to `1` has nonnegative pressure for **every** `PlanePrice v`
and **every** absolute value `v` — in particular also for nontrivial `v`, where the price is no
longer blind to coefficient magnitude.  The unit coordinate of the Item 159 encoding is exactly
such a coefficient, so `literalCharArray_pressure_nonneg` closes §3.4 (2).

Consequence for the route: on the Item 159 array a strict contraction (`pressure < 0`) cannot
come from the absolute value; it needs a negative score (or a different encoding).  This
corrects the parenthetical "or a nontrivial absolute value" of `ATG.md:7828-7830` and of the
`ATG.json` summary of Item 161.

As in Items 160–161, the statements quantify over `p : PlanePrice v`; no such price is
constructed in the repository, so they are conditional on its existence (non-vacuity caveat of
`PROBLEM-162.md` §3.4 (3)).  No Type-II estimate is claimed.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
open B1B1Port.MA10
open B1B1Port.MA20

namespace B1B1Port.MA21

noncomputable section
open scoped Classical

/-! ## The floor for an arbitrary zero-score array with a unit coefficient -/

/-- **Floor fact.**  Let `a` be a graded array over `ℂ` whose score vanishes at a degree `d` and
whose coefficient at some label `l` and `d` is `1`.  Then for every absolute value `v` and every
`p : PlanePrice v`, the pressure of `a` is nonnegative.

The one-copy sector at `(l, d)` has value `1`; `Price.entry_le_cost` bounds its cost below by
`logBot (v 1) = 0`, and with zero score this is exactly `0 ≤ rate`, hence `0 ≤ pressure`. -/
theorem pressure_nonneg_of_coeff_eq_one {L X I : Type} [Finite L] [Finite X] [Finite I]
    (v : AbsoluteValue ℂ ℝ) (p : PlanePrice v) (a : Graded ℂ L X I) (l : L) (d : Deg X I)
    (hcoeff : a.coeff l d = 1) (hscore : a.score d = 0) :
    (0 : EReal) ≤ a.pressure p := by
  let z : (Fin 1 → L) × Word 1 d := (fun _ => l, ⟨fun _ => d, by simp⟩)
  have hval : a.sector 1 d z = 1 := by
    simp [Graded.sector_apply, z, hcoeff]
  have hent := p.entry_le_cost (a.sectorView_separates 1 d) (a.sector 1 d) z
  rw [hval, map_one] at hent
  have hzero : logBot (1 : ℝ) = 0 := by simp [logBot]
  rw [hzero] at hent
  have hcost : ((0 : ℝ) : WithBot ℝ) ≤ a.cost p 1 d := hent
  refine a.le_pressure p Nat.zero_lt_one (d := d) ?_
  rw [hscore]
  simpa using hcost

/-! ## The Item 159 literal character array -/

/-- The bare Item 159 encoding has nonnegative pressure for **every** absolute value and every
price over it: the unit coordinate `bridgeA U N none = 1` pins the one-copy sector at `baseDeg`.
This is `PROBLEM-162.md` §3.4 (2). -/
theorem literalCharArray_pressure_nonneg (U N : ℕ) (v : AbsoluteValue ℂ ℝ) (p : PlanePrice v) :
    (0 : EReal) ≤ (literalCharArray U N).pressure p := by
  refine pressure_nonneg_of_coeff_eq_one v p (literalCharArray U N) none baseDeg ?_ ?_
  · simp [literalCharArray, bridgeA, baseDeg]
  · simp [literalCharArray]

/-- Consequently the Item 159 encoding never has strictly contracting pressure, whatever the
absolute value and the price. -/
theorem not_literalCharArray_pressure_neg (U N : ℕ) (v : AbsoluteValue ℂ ℝ) (p : PlanePrice v) :
    ¬ ((literalCharArray U N).pressure p < 0) :=
  not_lt.mpr (literalCharArray_pressure_nonneg U N v p)

end

end B1B1Port.MA21

#print axioms B1B1Port.MA21.pressure_nonneg_of_coeff_eq_one
#print axioms B1B1Port.MA21.literalCharArray_pressure_nonneg
#print axioms B1B1Port.MA21.not_literalCharArray_pressure_neg
