import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Presentation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice

/-!
# A universal upper bound for the mirror reveal increment

`mirrorBound` gives an eventual lower bound for the same increment.  The bound here is the
ordinary Reveal estimate: the permuted word has at most `q^n` values, so copying it to the reveal
site costs at most the corresponding pair width times `n * log q`.  No `MirrorData` is needed.
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- The reveal-cost increment is at most the pair width times the logarithmic size of the
word alphabet.  Geometrically, the pair width at `[-1,1]` is `sqrt 2`. -/
theorem mirror_reveal_center_le {q n : ℕ} [Fact q.Prime]
    (J : PlanePrice (trivAV (ZMod q))) (S K₁ : Finset Plane) :
    J.center (baseView q n S K₁ ⊔ View.copy !₂[-1, 1] permuted) -
        J.center (baseView q n S K₁) ≤
      Flat.width ({0, !₂[-1, 1]} : Finset Plane) * (n * Real.log q) := by
  have hcard : Nat.card (Set.range (permuted (q := q) (n := n))) ≤ q ^ n := by
    calc
      _ ≤ Nat.card (Fin n → ZMod q) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
      _ = q ^ n := by simp [Nat.card_eq_fintype_card]
  have hlog : Real.log (Nat.card (Set.range (permuted (q := q) (n := n)))) ≤
      n * Real.log q := by
    calc
      _ ≤ Real.log ((q : ℝ) ^ n) := by
        apply Real.log_le_log
        · exact_mod_cast (Nat.card_pos : 0 < Nat.card (Set.range (permuted (q := q) (n := n))))
        · exact_mod_cast hcard
      _ = n * Real.log q := by rw [Real.log_pow]
  calc
    _ ≤ J.center (View.copy !₂[-1, 1] (permuted (q := q) (n := n))) := by
      have h := J.center_sup_le (baseView q n S K₁) (View.copy !₂[-1, 1] permuted)
      linarith
    _ = Flat.width (insert 0 ({!₂[-1, 1]} : Finset Plane)) *
        Real.log (Nat.card (Set.range (permuted (q := q) (n := n)))) := by
      rw [show View.copy !₂[-1, 1] (permuted (q := q) (n := n)) =
        View.copies ({!₂[-1, 1]} : Finset Plane) permuted by simp]
      exact J.center_copies_range _ _
    _ ≤ _ := by
      rw [show insert 0 ({!₂[-1, 1]} : Finset Plane) = {0, !₂[-1, 1]} by simp]
      rw [Flat.Cap.width_pair]
      exact mul_le_mul_of_nonneg_left hlog dist_nonneg

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
