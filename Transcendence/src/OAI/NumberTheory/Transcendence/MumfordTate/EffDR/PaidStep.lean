module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.LogRecord
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.PPPaid
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel

/-!
# Integral certificate to a denominator

The log class entering the record matches an integral universal tray class
at a precision where this is even an equality via an untruncated comparison.
Along a base-change embedding this transfers as a match at the given
precision. Thus one can pay for the record after base change, by comparison
for models.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Cube
open Deep Deep.Period Arith.Local LogFam

attribute [local irreducible]
  TraySh.U TraySh.U.map CxSh.sectionCx CxSh.god
  CxSh.Arrow.rg CxSh.Hom.rg

attribute [local irreducible] TraySh.trunc

variable {J : Type} [SmallCategory J]

variable {p : ℕ} [Fact p.Prime] {A : Cell J} {i : ℤ}

section Transfer

open LogSch

attribute [local irreducible] Coeffs.Arrow.hcell

variable {M : J ⥤ Families ℤ}
    {F : J ⥤ Families ℚ} {G : J ⥤ Families (Qpbar p)}
    (m : DMap F M (unitsMap gen))
    (u : ℚ →+* Qpbar p) (bc : DMap G F (unitsMap (Sp.map u)))

private lemma overBC :
    OverModel (chart M) (algebraMap ℤ (W p)) (bc.total ≫ m.total) := by
  intro j
  change ((bc.app j).hom.hom ≫ (m.app j).hom.hom) ≫ _ = _
  rw [chart_geom, ← Subsingleton.elim (u.comp (algebraMap ℤ ℚ)) (generify _), Sp.map_comp]
  exact congrArg LogSch.Hom.hom (((m.comp bc).app j).w)

private lemma transfer {L : ℕ∞} {a : Permits F} (b : Permits G)
    {x : (coeffs F).hcell A i} {y : ((chart M).UB L).hcell A i}
    (h : Matches a x ((famU _ m (le_refl L)).hcell A i y)) :
    (overBC m u bc).Agrees b L (bc.coeffArrow.hcell A i x) y := by
  have e : ((famU u bc (le_refl L)).comp (famU _ m le_rfl)).arrow =
      ((overBC m u bc).gen L).arrow := by
    erw [famU, famU, PLRingCoeffs.Chart.comp_UBmap, OverModel.gen]
    exact PLRingCoeffs.Chart.UBmap_arrow_congr (Subsingleton.elim ..)
      ((PLRingCoeffs.Map.comp_arrow ..).trans (plsMap_comp _ _).symm)
  rw [OverModel.Agrees, ← TrayCoeffs.Map.hcell_congr e, TrayCoeffs.Map.hcell_comp_apply]
  exact Matches.transfer a b u bc _ h

end Transfer

variable {pp : PP} [pp.Model] {L : ℕ}

namespace LogRecord

noncomputable def hcellToDR {S : LogSch} {J : Type} [SmallCategory J]
    {F : J ⥤ LogFam S} (A : Cell J) (i : ℤ) :
    (coeffs F).hcell A i →+ (A.coh (DR F)).H i :=
  (AddEquiv.cast (M := fun G => ((A.coh G).H i : Type _)) (DR_eq F).symm).toAddMonoidHom

noncomputable def drToHcell {S : LogSch} {J : Type} [SmallCategory J]
    {F : J ⥤ LogFam S} (A : Cell J) (i : ℤ) :
    (A.coh (DR F)).H i →+ (coeffs F).hcell A i :=
  (AddEquiv.cast (M := fun G => ((A.coh G).H i : Type _)) (DR_eq F)).toAddMonoidHom

noncomputable def recordCoeffs {K : Type} [Field K] (X : J ⥤ SNC K) (A : Cell J) (i : ℤ) :
    (coeffs (logs X)).hcell A i →+ (A.map (opn X)).HD i :=
  (record X A i).comp (hcellToDR (F := logs X) A i)

lemma hcellToDR_heq {S : LogSch} {J : Type} [SmallCategory J]
    {F : J ⥤ LogFam S} (A : Cell J) (i : ℤ) (x : (coeffs F).hcell A i) :
    HEq (hcellToDR (F := F) A i x) x := by
  change HEq (cast (congrArg (fun G : Jᵒᵖ ⥤ Cx => ((A.coh G).H i : Type _)) (DR_eq F).symm) x) x
  exact cast_heq _ x

private lemma hcellToDR_natural {S T : LogSch} {J : Type} [SmallCategory J]
    {F : J ⥤ LogFam S} {G : J ⥤ LogFam T} {u : S ⟶ T}
    (f : DMap F G u) (A : Cell J) (i : ℤ)
    (x : (coeffs G).hcell A i) :
    (A.cohNat f.dr).H i (hcellToDR (F := G) A i x) =
      hcellToDR (F := F) A i (f.coeffArrow.hcell A i x) := by
  have hmain : HEq ((A.cohNat f.dr).H i (hcellToDR (F := G) A i x))
      ((A.cohNat f.coeffArrow.rg).H i x) := by
    refine DMap.of_rg (f := f) (α := RingHom.id (T.X.𝒪.Sections))
      (β := RingHom.id (S.X.𝒪.Sections))
      (P := fun G' F' _ _ nat =>
        ∀ (y : (A.coh G').H i) (z : (coeffs G).hcell A i),
          HEq y z → HEq ((A.cohNat nat).H i y) ((A.cohNat f.coeffArrow.rg).H i z))
      ?_ (hcellToDR (F := G) A i x) x (hcellToDR_heq A i x)
    intro y z hyz
    have hyz' : y = z := eq_of_heq hyz
    subst hyz'
    exact HEq.rfl
  have hcast : HEq (hcellToDR (F := F) A i (f.coeffArrow.hcell A i x))
      ((A.cohNat f.coeffArrow.rg).H i x) :=
    hcellToDR_heq A i ((A.cohNat f.coeffArrow.rg).H i x)
  exact eq_of_heq (hmain.trans hcast.symm)

lemma snView_heq (X : J ⥤ SNC (Qpbar p)) (A : Cell J) (i : ℤ)
    (x : (coeffs (logs X)).hcell A i) :
    HEq (Period.snView X A i x) x := by
  rw [Period.snView_apply]
  have h1 : HEq (cast (congrArg (fun C => (C.hcell A i : Type _)) (Period.snView_coeffs X)) x) x :=
    cast_heq _ x
  have h2 : Piece.view X A i (coeffs (snF p))
      (cast (congrArg (fun C => (C.hcell A i : Type _)) (Period.snView_coeffs X)) x) =
      cast (congrArg (fun C => (C.hcell A i : Type _)) (Period.snView_coeffs X)) x := rfl
  rw [h2]
  have h3 : HEq (cast (congrArg (fun F => (Piece.H X A i F : Type _)) (Period.snView_Log_eq p)).symm
      (cast (congrArg (fun C => (C.hcell A i : Type _)) (Period.snView_coeffs X)) x))
      (cast (congrArg (fun C => (C.hcell A i : Type _)) (Period.snView_coeffs X)) x) :=
    cast_heq _ _
  exact h3.trans h1

lemma snClass_eq_recordCoeffs (X : J ⥤ SNC (Qpbar p)) (A : Cell J) (i : ℤ)
    (x : (coeffs (logs X)).hcell A i) :
    Period.snClass X A i x = recordCoeffs X A i x := by
  unfold Period.snClass recordCoeffs
  change Piece.record X A i _ (Geo.LogToD (Qpbar p)) (Period.snView X A i x) =
    record X A i (hcellToDR (F := logs X) A i x)
  rw [show record X A i (hcellToDR (F := logs X) A i x) =
      Piece.record X A i _ (Geo.LogToD (Qpbar p)) (hcellToDR (F := logs X) A i x) from rfl]
  exact congrArg (fun z => Piece.record X A i _ (Geo.LogToD (Qpbar p)) z)
    (eq_of_heq ((snView_heq X A i x).trans (hcellToDR_heq A i x).symm))

private lemma paid_here {X : J ⥤ SNC (Qpbar p)}
    {M : J ⥤ Families ℤ} (proper : ∀ j, IsProper (M.obj j).π.hom)
    {k : Period.total (logs X) ⟶ Period.total M}
    {hk : OverModel (chart M) (algebraMap ℤ (W p)) k}
    {x : (coeffs (logs X)).hcell A i} {y : ((chart M).UB L).hcell A i}
    (h : hk.Agrees (permits_sn X) L x y) :
    pp.Paid (recordCoeffs X A i x) L := by
  have sq := hk.square_snCenters (fun j => (chart_geom M j).symm ▸ proper j)
  obtain ⟨t,e,_⟩ := PP.Model.sn (pp := pp) sq (sq.overCenter hk) h
  exact ⟨t, by rw [← snClass_eq_recordCoeffs X A i x]; exact e⟩

set_option maxHeartbeats 1200000 in
lemma paid (u : ℚ →+* Qpbar p) {X : J ⥤ SNC ℚ} {a : Permits (logs X)}
    {M : J ⥤ Families ℤ} (proper : ∀ j, IsProper (M.obj j).π.hom)
    (m : DMap (logs X) M (LogSch.unitsMap gen))
    {x : (coeffs (logs X)).hcell A i} {y : ((chart M).UB L).hcell A i}
    (h : Matches a x ((famU _ m le_rfl).hcell A i y)) :
    pp.Paid ((A.mapBase (opn X) (Sp.map u)).pullD i (recordCoeffs X A i x)) L := by
  have ht : pp.Paid (recordCoeffs (extend X u) A i ((bc X u).coeffArrow.hcell A i x)) L :=
    paid_here (pp := pp) proper (transfer m u (bc X u) (permits_sn (extend X u)) h)
  have hpull : (A.mapBase (opn X) (Sp.map u)).pullD i (recordCoeffs X A i x) =
      recordCoeffs (extend X u) A i ((bc X u).coeffArrow.hcell A i x) := by
    change (A.mapBase (opn X) (Sp.map u)).pullD i
        (record X A i (hcellToDR (F := logs X) A i x)) =
      record (extend X u) A i
        (hcellToDR (F := logs (extend X u)) A i ((bc X u).coeffArrow.hcell A i x))
    rw [pull_record X A i u (hcellToDR (F := logs X) A i x)]
    exact congrArg (record (extend X u) A i)
      (hcellToDR_natural (f := bc X u) (A := A) (i := i) x)
  exact (congrArg (fun t => pp.Paid t L) hpull).mpr ht

end LogRecord

namespace Frame.Room

variable {F : Frame J} (h : F.Room L)

private lemma natX_cast_apply {P Q Q' : Jᵒᵖ ⥤ Cx} (e : Q = Q')
    (g : Cx.NatX P Q) (A : Cell J) (i : ℤ) (y : ((A.coh P).H i : Type _)) :
    cast (congrArg (fun R : Jᵒᵖ ⥤ Cx => ((A.coh R).H i : Type _)) e)
      ((A.cohNat g).H i y) =
    (A.cohNat (cast (congrArg (fun R : Jᵒᵖ ⥤ Cx => Cx.NatX P R) e) g)).H i y := by
  cases e
  rfl

private lemma evalTray_castEq {F : Frame J} {L : ℕ} (h : F.Room L) :
    h.evalTray =
      cast (congrArg (fun Q : Jᵒᵖ ⥤ Cx =>
        Cx.NatX (F.tray L).cdga.cx.Rsections Q) (DR_eq F.lb).symm)
        ((AffineU.forms F.permitsB h.atB).rg.comp
          (F.genericTray L).cdga.cx.rg) := by
  rfl

private lemma match_eval (y : (F.tray L).hcell A i) :
    Matches F.permitsB
      ((A.cohNat ((AffineU.forms F.permitsB h.atB).rg.comp
        (F.genericTray L).cdga.cx.rg)).H i y)
      ((F.genericTray L).hcell A i y) := by
  erw [Cell.cohNat_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  exact Matches.full _ h.atB _

set_option maxHeartbeats 1000000 in
lemma paid (u : ℚ →+* Qpbar p) (proj : F.projective)
    (a : ℕ) (y : F.ModelH L a A i) :
    pp.Paid ((A.mapBase F.U (Sp.map u)).pullD i
      (F.record a A i ((A.cohNat (h.evalTrayFil a)).H i y))) L := by
  have sq := h.evalTrayFil_inc a
  rw [F.record_log a proj]
  erw [← AddMonoidHom.comp_apply (g := (A.cohNat (drInc F.lb a)).H i),
    ← Cx.Hom.comp_H, ← Cell.cohNat_comp, ← sq, Cell.cohNat_comp, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply]
  have hp (j) : IsProper (F.lm.obj j).π.hom := by
    change IsProper (F.M.obj j).π
    have := proj.1 j
    exact IsProjective.isProper _
  set xBody := (((A.cohNat ((AffineU.forms F.permitsB h.atB).rg.comp
      (F.genericTray L).cdga.cx.rg)).H i).comp ((A.cohNat ((F.tray L).fil a).ι.rg).H i)) y with hxBody
  have hx : LogRecord.hcellToDR (F := F.lb) A i xBody =
      (((A.cohNat h.evalTray).H i).comp ((A.cohNat ((F.tray L).fil a).ι.rg).H i)) y := by
    have hcast := natX_cast_apply (A := A) (i := i)
      (e := (DR_eq F.lb).symm)
      (((AffineU.forms F.permitsB h.atB).rg.comp
        (F.genericTray L).cdga.cx.rg))
      (((A.cohNat ((F.tray L).fil a).ι.rg).H i) y)
    have hnat := congrArg
      (fun g : Cx.NatX (F.tray L).cdga.cx.Rsections (DR F.lb) =>
        (A.cohNat g).H i (((A.cohNat ((F.tray L).fil a).ι.rg).H i) y))
      (evalTray_castEq h)
    rw [hxBody]
    rw [AddMonoidHom.comp_apply]
    exact hcast.symm.trans hnat.symm
  let xLogs : ((coeffs (LogRecord.logs (F.pair proj))).hcell A i : Type _) :=
    cast (congrArg (fun F' : J ⥤ LogFam (LogSch.units (Sp ℚ)) =>
      ((coeffs F').hcell A i : Type _))
      (rfl : LogRecord.logs (F.pair proj) = F.lb)).symm xBody
  have hxLogs : LogRecord.hcellToDR (F := LogRecord.logs (F.pair proj)) A i xLogs =
      (((A.cohNat h.evalTray).H i).comp ((A.cohNat ((F.tray L).fil a).ι.rg).H i)) y := by
    exact hx
  have hmodel := match_eval h (((A.cohNat ((F.tray L).fil a).ι.rg).H i) y)
  have ht := LogRecord.paid (pp := pp) u (X := F.pair proj) (x := xLogs) hp F.generic hmodel
  exact (congrArg (fun t : ((A.coh (DR (LogRecord.logs (F.pair proj)))).H i : Type _) =>
    pp.Paid ((A.mapBase F.U (Sp.map u)).pullD i
      (LogRecord.record (F.pair proj) A i t)) L) hxLogs).mp ht

end Frame.Room

lemma Ticket.isDenom [Accounting] [ArtinKit]
    {X : Cell (SchFT ℚ)} {r a N : ℕ} {x : X.HD i}
    (h : IntegralSearch.Ticket r a (N • x)) :
    pp.IsDenom x r N := by
  obtain ⟨s,large,c⟩ := h
  obtain ⟨y,hy⟩ := Accounting.model s a _ c
  intro q _ u
  apply PP.isDenom_via s.exactTest.2 (s.A.isCart_mapBase s.F.center.U (Sp.map u))
  rw [← hy]
  exact PP.Paid.antitone pp (s.room.atCenter.paid u s.cech.projective a y) large

end OAI.NumberTheory.Transcendence.IntegralSearch
