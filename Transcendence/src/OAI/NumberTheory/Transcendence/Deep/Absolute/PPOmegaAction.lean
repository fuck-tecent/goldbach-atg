module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmega
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPAction
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPDR

/-! Operations through the comparison to log de Rham. -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local Weave LogFam

attribute [local irreducible] TraySh.U TraySh.U.map TraySh.trunc
  Coeffs.Arrow.hcell CxSh.Arrow.rg CxSh.god CxSh.Hom.rg

variable (p : ℕ) [Fact p.Prime]

abbrev Ωc : Coef (sites (snF p)) :=
  fun _ => coeffs (snF p)

abbrev Ωbc : Coef (sites (snF p)) :=
  fun L => (snBrutal p L).cdga.cx

abbrev Ωres (g : GQp p) :=
  omegaMap (permits p) (permits_sn (snBC g)) g.toRingHom (snTwist g)

abbrev aΩ : CAction snBC (Ωc p) where
  res _ g := (snTwist g).coeffArrow
  cup _ := (forms (snF p)).cup

abbrev aΩb : CAction snBC (Ωbc p) where
  res h g := ((Ωres p g).truncMap h).arrow.cxOver (snBC g)
  cup L := (snBrutal p L).cdga.cup

abbrev truncC : (Ωc p).Map (Ωbc p) :=
  fun L => ((snOmega p).toTrunc L).arrow.cdga.cx

abbrev basicC : (Sc p).Map (Ωbc p) :=
  fun L => (snBasic p L).arrow.cdga.cx

lemma truncC_maps : CMaps (aΩ p) (aΩb p) (truncC p) where
  cup L := ((snOmega p).toTrunc L).arrow.cdga.cup
  res {L K} h g := TrayCoeffs.Arrow.cx_square
    (u := (Ωres p g).arrow)
    (v := (((snOmega p).toTrunc K).reindex (snBC g)).arrow)
    (w := ((snOmega p).toTrunc L).arrow)
    (x := ((Ωres p g).truncMap h).arrow) (by
      rw [TrayCoeffs.reindex_toTrunc]
      exact (omega_trunc_sq (permits p) (permits_sn (snBC g)) g.toRingHom (snTwist g) h).symm)

lemma basicC_maps : CMaps (aS p) (aΩb p) (basicC p) where
  cup L := (snBasic p L).arrow.cdga.cup
  res {L K} h g := TrayCoeffs.Arrow.cx_square
    (v := ((snBasic p K).reindex (snBC g)).arrow) (by
      rw [snBasic_reindex]
      exact (omega_sq _ _ g.toRingHom (snTwist g) h).symm)

abbrev ΩSeries := (Ωbc p).rg
abbrev ωAct := (aΩb p).rg

abbrev snTruncate := (truncC p).rg
abbrev snBasicMap : (SSeries p).Map (ΩSeries p) := (basicC p).rg

private lemma map_cast_apply_local {J : Type*} [Category* J] {P P' Q : Series.{0} J}
    (e : P = P') (f : P'.Map Q) (L : ℕ) :
    (Eq.mpr (congrArg (fun F : Series.{0} J => F.Map Q) e) f) L =
      Eq.mpr (congrArg (fun R => Cx.NatX R (Q L)) (congrFun e L)) (f L) := by
  subst P'
  rfl

private lemma cut_zero_hyper_local {J : Type*} [Category* J]
    (S : DiffSpace.SheafTheory) (X : J ⥤ DiffSpace) {T : Jᵒᵖ ⥤ Cx} (d : ℤ)
    (f : Cx.NatX (S.coeffs X).Rsections T)
    (h : f.comp ((S.coeffs X).cut d).ι.rg = 0) :
    (Eq.mpr (congrArg (fun R => Cx.NatX R T) (S.hyper_eval X)) f).comp
      ((S.cut d).ι.hyper.eval X) = 0 := h

private lemma cut_zero_logFamily_local {J : Type*} [Category* J] {S : LogSch}
    (X : J ⥤ LogFam S) {T : Jᵒᵖ ⥤ Cx} (d : ℤ)
    (f : Cx.NatX (coeffs X).Rsections T)
    (h : f.comp ((coeffs X).cut d).ι.rg = 0) :
    (Eq.mpr (congrArg (fun R => Cx.NatX R T) (LogFam.DR_eq X)) f).comp
      (LogFam.drInc X d) = 0 :=
  cut_zero_hyper_local DiffSpace.deRham (LogFam.spaces X) d f h

private lemma cut_zero_log_local {K : Type} [CommRing K]
    {T : (SNC K)ᵒᵖ ⥤ Cx} (d : ℤ)
    (f : Cx.NatX (coeffs (SnPair.log (Sp K))).Rsections T)
    (h : f.comp ((coeffs (SnPair.log (Sp K))).cut d).ι.rg = 0) :
    (Eq.mpr (congrArg (fun R => Cx.NatX R T)
      ((Geo.Log_eq K).trans (LogFam.DR_eq (SnPair.log (Sp K))))) f).comp
      (Geo.Loginc K d) = 0 :=
  cut_zero_logFamily_local (SnPair.log (Sp K)) d f h

private lemma cut_rg_zero_local {J : Type*} [Category* J] {S : Sites J}
    (T : TrayCoeffs S) (L : ℕ) :
    ((T.toTrunc L).cdga.cxHom.arrow.rg).comp ((T.cdga.cx.cut L).ι.rg) = 0 := by
  rw [Coeffs.Hom.rg_arrow, ← Coeffs.Hom.rg_comp, TrayCoeffs.toTrunc_cut, Coeffs.Hom.rg_zero]

private lemma dr_heq_local {J : Type*} [Category* J] {S T : LogSch}
    {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T} {u : S ⟶ T} (f : LogFam.DMap X Y u) :
    HEq f.dr f.coeffArrow.rg :=
  heq_of_eq f.dr_eq

private lemma cup_heq_local {J : Type*} [Category* J] {S : LogSch} (X : J ⥤ LogFam S) :
    HEq (LogFam.drCup X) (LogFam.forms X).cup.rg :=
  heq_of_eq (DiffSpace.cup_eval (LogFam.spaces X))

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  DiffSpace.derivedF DiffSpace.sectionsF DiffSpace.incF DiffSpace.leF
  DiffSpace.intoF DiffSpace.incΓF DiffSpace.leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar

lemma logSeries_eq_local : LogSeries p = (Ωc p).rg :=
  funext fun _ => (Geo.Log_eq _).trans (LogFam.DR_eq (snF p))

noncomputable def snTruncLog : (LogSeries p).Map (ΩSeries p) :=
  Eq.mpr (congrArg (fun F : Series.{0} (Sn p) => F.Map (ΩSeries p)) (logSeries_eq_local p))
    (snTruncate p)

private lemma preserves_cast_local {q : ℕ} [Fact q.Prime]
    {P P' Q : Series.{0} (Sn q)} {a : Actions snBC P} {a' : Actions snBC P'}
    {b : Actions snBC Q} {f : P'.Map Q}
    (e : P = P')
    (hr : ∀ {L K : ℕ} (h : (K : ℕ∞) ≤ L) (g : GQp q), HEq (a.res h g) (a'.res h g))
    (hc : ∀ L, HEq (a.cup L) (a'.cup L))
    (h : Preserves a' b f) :
    Preserves a b (show P.Map Q from by rw [e]; exact f) := by
  subst P'
  have ea : a = a' := by
    cases a with
    | mk res cup =>
      cases a' with
      | mk res' cup' =>
        have er : @res = @res' := by
          funext L K k g
          exact eq_of_heq (hr k g)
        have ec : cup = cup' := funext fun L => eq_of_heq (hc L)
        cases er
        cases ec
        rfl
  subst a'
  exact h

set_option maxHeartbeats 4000000 in
lemma trunc_preserves : Preserves (logAct p) (ωAct p) (snTruncLog p) := by
  unfold snTruncLog
  exact preserves_cast_local (a := logAct p) (a' := (aΩ p).rg) (b := ωAct p)
    (f := snTruncate p) (logSeries_eq_local p)
    (fun _ g => dr_heq_local (snTwist g)) (fun _ => cup_heq_local (snF p)) (truncC_maps p).preserves

lemma basic_preserves : Preserves (sAct p) (ωAct p) (snBasicMap p) :=
  (basicC_maps p).preserves

private lemma rg_toTrunc_cut {J : Type*} [Category* J] {S : Sites J}
    (T : TrayCoeffs S) (L : ℕ) :
    ((T.toTrunc L).cdga.cxHom.arrow.rg).comp ((T.cdga.cx.cut L).ι.rg) = 0 := by
  rw [Coeffs.Hom.rg_arrow, ← Coeffs.Hom.rg_comp, TrayCoeffs.toTrunc_cut, Coeffs.Hom.rg_zero]

set_option maxHeartbeats 4000000 in
lemma snTruncate_zero (L : ℕ) :
    (snTruncLog p L).comp (Geo.Loginc (Qpbar p) L) = 0 := by
  change ((Eq.mpr (congrArg (fun F : Series.{0} (Sn p) => F.Map (ΩSeries p))
    (logSeries_eq_local p)) (snTruncate p)) L).comp (Geo.Loginc (Qpbar p) L) = 0
  rw [map_cast_apply_local (logSeries_eq_local p) (snTruncate p) L]
  exact cut_zero_log_local L (snTruncate p L) (cut_rg_zero_local (snOmega p) L)

lemma snBasic_qiso [Tray.Poincare.{0}] (L : ℕ) : (snBasicMap p L).Qiso := by
  have h : (snBasic p L).FQ :=
    (permits p).basic_fq (sn_good p) (Tray.Frame.safe_coe _ _)
  change (snBasic p L).cdga.cxHom.arrow.rg.Qiso
  rw [Coeffs.Hom.rg_arrow]
  exact fun i => (h.qiso i.unop).rg

end OAI.NumberTheory.Transcendence.Deep.Period
