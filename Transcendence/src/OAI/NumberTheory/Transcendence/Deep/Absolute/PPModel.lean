module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPSpec
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmega
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPEval
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Piece
public import OAI.NumberTheory.Transcendence.Deep.Integral.Period

/-!
# Compatibility with model evaluation

For a diagram of good pairs with a model, consider an integral
universal tray cohomology class on the model. Evaluate it on log
differentials in the generic fibre. Suppose we obtain the reduction
of a log de Rham class x up to the given filtration cutoff.

Then the period comparison applied to x agrees (at this filtration cutoff)
with what one gets by evaluating the model class on valuation rings in PD
period rings. See `PP.Model`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep

open Arith.Local LogFam Geo

namespace Period

attribute [local irreducible] CxSh.Arrow.rg CxSh.god Coeffs.Arrow.hcell

variable {p : ℕ} [Fact p.Prime] {J : Type*} [Category* J]
    (X : J ⥤ SNC (Qpbar p)) (Y : Cell J) (i : ℤ)

lemma addEquiv_cast_symm_apply {ι : Type*} {M : ι → Type*} [∀ i, Add (M i)]
    {i j : ι} (h : i = j) (x : M j) :
    (AddEquiv.cast (M := M) h).symm x = cast (congrArg M h.symm) x := by
  cases h
  rfl

lemma addEquiv_cast_trans3_apply {ι κ : Type*} {M : ι → Type*} [∀ i, Add (M i)]
    {N : κ → Type*} [∀ j, Add (N j)]
    {i i' : ι} {j j' : κ} (hC : i = i') (hN : j = j')
    (eMid : M i' ≃+ N j') (x : M i) :
    ((AddEquiv.cast (M := M) hC).trans
        ((eMid).trans ((AddEquiv.cast (M := N) hN).symm))) x =
      cast (congrArg N hN.symm) (eMid (cast (congrArg M hC) x)) := by
  cases hC
  cases hN
  rfl

lemma snView_coeffs (X : J ⥤ SNC (Qpbar p)) :
    coeffs (X ⋙ snF p) = (coeffs (snF p)).pre X :=
  LogFam.coeffs_reindex (snF p) X

lemma snView_Log_eq (p : ℕ) [Fact p.Prime] :
    Log (Qpbar p) = (coeffs (snF p)).Rsections :=
  (Geo.Log_eq (Qpbar p)).trans (LogFam.DR_eq (snF p))

def snView :
    (coeffs (X ⋙ snF p)).hcell Y i ≃+
      Piece.H X Y i (Log (Qpbar p)) :=
  let eDom : (coeffs (X ⋙ snF p)).hcell Y i ≃+
      ((coeffs (snF p)).pre X).hcell Y i :=
    AddEquiv.cast (M := fun C => C.hcell Y i) (snView_coeffs X)
  let eMid := Piece.view X Y i (coeffs (snF p))
  let eCod : Piece.H X Y i ((coeffs (snF p)).Rsections) ≃+
      Piece.H X Y i (Log (Qpbar p)) :=
    (AddEquiv.cast (M := fun F => Piece.H X Y i F) (snView_Log_eq p)).symm
  eDom.trans (eMid.trans eCod)

set_option maxHeartbeats 1000000 in
lemma snView_apply (x : (coeffs (X ⋙ snF p)).hcell Y i) :
    snView X Y i x =
      cast (congrArg (fun F => (Piece.H X Y i F : Type _)) (snView_Log_eq p)).symm
        (Piece.view X Y i (coeffs (snF p))
          (cast (congrArg (fun C => (C.hcell Y i : Type _)) (snView_coeffs X)) x)) := by
  change ((AddEquiv.cast (M := fun C => C.hcell Y i) (snView_coeffs X)).trans
      ((Piece.view X Y i (coeffs (snF p))).trans
        ((AddEquiv.cast (M := fun F => Piece.H X Y i F) (snView_Log_eq p)).symm))) x = _
  exact addEquiv_cast_trans3_apply
    (M := fun C => (C.hcell Y i : Type _))
    (N := fun F => (Piece.H X Y i F : Type _))
    (hC := snView_coeffs X) (hN := snView_Log_eq p)
    (eMid := Piece.view X Y i (coeffs (snF p))) x

/-- De Rham class associated to a log de Rham cohomology class on pairs. -/
def snClass :
    (coeffs (X ⋙ snF p)).hcell Y i →+ (Y.map (X ⋙ openF p)).HD i :=
  (Piece.record X Y i _ (LogToD (Qpbar p))).comp
    (snView X Y i).toAddMonoidHom

variable (Z : J ⥤ SchFT (Qpbar p))

/-- Switch from integral periods on the cell to ones on the diagram. -/
abbrev toPiece (L : ℕ∞) :
    PP.PC p L ⊗[ℤ_[p]] (Y.map Z).ETZ p i →ₗ[PP.PC p L]
      PP.PC p L ⊗[ℤ_[p]] Y.ETZX (Z ⋙ SFT.forget _) p i :=
  (Y.mapETZX Z (SFT.forget _) p i).toLinearMap.baseChange _

variable {Z Y i}

/-- x and y have matching periods: pp(x) has a lift to integral
periods, which can be verified at all finite precisions against
evaluations of y. -/
def Ticket (pp : PP) (L : ℕ)
    {M : J ⥤ LogSch} {B : Type} [CommRing B]
    {c : LogSch.DChart (Prelog.units B).bundle M} {α : B →+* W p}
    {l : LogCenters (Z ⋙ arith p) .small M} (hl : OverCenter c α l)
    (x : (Y.map Z).HD i) (y : (c.UB L).hcell Y i) : Prop :=
  ∃ t, pp.trunc L x = PP.pay L t ∧
    ∀ n, PM.period p (.fine L) n ((baseO p).reindex Z) Y i (toPiece Y i Z L t) =
      (hl.eval (.fine L) n).hcell Y i y

end Period

namespace PP

open Period

class Model (pp : PP) : Prop extends Spec pp where
  sn {p : ℕ} [Fact p.Prime] {J : Type} [SmallCategory J]
    {X : J ⥤ SNC (Qpbar p)} {Y : Cell J} {i : ℤ} {M : J ⥤ LogSch}
    {B : Type} [CommRing B] {c : LogSch.DChart (Prelog.units B).bundle M} {α : B →+* W p}
    {m : total (X ⋙ snF p) ⟶ M} {l : LogCenters ((X ⋙ openF p) ⋙ arith p) .small M}
    (sq : Square m l) {hm : OverModel c α m}
    (hl : OverCenter (X := X ⋙ openF p) c α l) {L : ℕ}
    {x} {y} (r : hm.Agrees (permits_sn X) L x y) :
    Ticket pp L hl (snClass X Y i x) y

end PP

end OAI.NumberTheory.Transcendence.Deep
