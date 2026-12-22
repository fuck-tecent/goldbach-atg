module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel
public import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Along.Naive

/-!
Compatibility with model evaluation: version for smooth projective
diagrams.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep
open Arith.Local LogFam Geo

namespace Period

variable {p : ℕ} [Fact p.Prime]
  {J : Type*} [Category* J]
  (Z : J ⥤ SchFT (Qpbar p)) (Y : Cell J) (i : ℤ)

attribute [local irreducible] CxSh.Arrow.rg CxSh.god Coeffs.Arrow.hcell

lemma openView_coeffs_reindex (Z : J ⥤ SchFT (Qpbar p)) :
    coeffs (openUnits Z) = (coeffs (ofSFT (Sp (Qpbar p)))).pre Z :=
  LogFam.coeffs_reindex (ofSFT (Sp (Qpbar p))) Z

lemma openView_N_eq (p : ℕ) [Fact p.Prime] :
    N (Qpbar p) = (coeffs (ofSFT (Sp (Qpbar p)))).Rsections :=
  (Geo.N_eq (Qpbar p)).trans (LogFam.DR_eq (ofSFT (Sp (Qpbar p))))

lemma openView_N_hcell (Z : J ⥤ SchFT (Qpbar p)) (Y : Cell J) (i : ℤ) :
    (Piece.H Z Y i (N (Qpbar p)) : Type _) =
      (Piece.H Z Y i ((coeffs (ofSFT (Sp (Qpbar p)))).Rsections) : Type _) :=
  congrArg (fun F => (Piece.H Z Y i F : Type _)) (openView_N_eq p)

def openView :
    (coeffs (openUnits Z)).hcell Y i ≃+
      Piece.H Z Y i (N (Qpbar p)) :=
  let eDom : (coeffs (openUnits Z)).hcell Y i ≃+
      ((coeffs (ofSFT (Sp (Qpbar p)))).pre Z).hcell Y i :=
    AddEquiv.cast (M := fun C => C.hcell Y i) (openView_coeffs_reindex Z)
  let eMid := Piece.view Z Y i (coeffs (ofSFT (Sp (Qpbar p))))
  let eCod : Piece.H Z Y i ((coeffs (ofSFT (Sp (Qpbar p)))).Rsections) ≃+
      Piece.H Z Y i (N (Qpbar p)) :=
    (AddEquiv.cast (M := fun F => Piece.H Z Y i F) (openView_N_eq p)).symm
  eDom.trans (eMid.trans eCod)

set_option maxHeartbeats 1000000 in
lemma openView_apply (x : (coeffs (openUnits Z)).hcell Y i) :
    openView Z Y i x =
      cast (congrArg (fun F => (Piece.H Z Y i F : Type _)) (openView_N_eq p)).symm
        (Piece.view Z Y i (coeffs (ofSFT (Sp (Qpbar p))))
          (cast (congrArg (fun C => (C.hcell Y i : Type _)) (openView_coeffs_reindex Z)) x)) := by
  change ((AddEquiv.cast (M := fun C => C.hcell Y i) (openView_coeffs_reindex Z)).trans
      ((Piece.view Z Y i (coeffs (ofSFT (Sp (Qpbar p))))).trans
        ((AddEquiv.cast (M := fun F => Piece.H Z Y i F) (openView_N_eq p)).symm))) x = _
  exact addEquiv_cast_trans3_apply
    (M := fun C => (C.hcell Y i : Type _))
    (N := fun F => (Piece.H Z Y i F : Type _))
    (hC := openView_coeffs_reindex Z) (hN := openView_N_eq p)
    (eMid := Piece.view Z Y i (coeffs (ofSFT (Sp (Qpbar p))))) x

lemma cast_openView_dom_apply (x : (coeffs (openUnits Z)).hcell Y i) :
    cast (congrArg (fun C => (C.hcell Y i : Type _)) (openView_coeffs_reindex Z)) x = x := by
  apply cast_eq

lemma addEquiv_cast_trans_apply {ι : Type*} {M : ι → Type*} [∀ i, Add (M i)]
    {α : Type*} [Add α] {i j : ι} (h : i = j) (e : M j ≃+ α) (x : M i) :
    ((AddEquiv.cast (M := M) h).trans e) x = e (cast (congrArg M h) x) := by
  cases h
  rfl

def openViewDR :
    (((Y.coh (DR (Z ⋙ ofSFT (Sp (Qpbar p))))).H i : Type _)) ≃+
      Piece.H Z Y i (N (Qpbar p)) :=
  (AddEquiv.cast (M := fun F => (((Y.coh F).H i : Type _)))
    (LogFam.DR_eq (Z ⋙ ofSFT (Sp (Qpbar p))))).trans (openView Z Y i)

lemma openViewDR_apply (x : (((Y.coh (DR (Z ⋙ ofSFT (Sp (Qpbar p))))).H i : Type _))) :
    openViewDR Z Y i x =
      openView Z Y i
        (cast (congrArg (fun F => (((Y.coh F).H i : Type _)))
          (LogFam.DR_eq (Z ⋙ ofSFT (Sp (Qpbar p))))) x) := by
  change ((AddEquiv.cast (M := fun F => (((Y.coh F).H i : Type _)))
    (LogFam.DR_eq (Z ⋙ ofSFT (Sp (Qpbar p))))).trans (openView Z Y i)) x = _
  exact addEquiv_cast_trans_apply
    (M := fun F => (((Y.coh F).H i : Type _)))
    (LogFam.DR_eq (Z ⋙ ofSFT (Sp (Qpbar p)))) (openView Z Y i) x

lemma cohMapIso_cast_apply {C D : Type*} [Category* C] [Category* D]
    (A : Cell C) (F : C ⥤ D) {Q Q' : Dᵒᵖ ⥤ Cx} (i : ℤ) (h : Q = Q')
    (x : (((A.map F).coh Q).H i : Type _)) :
    ((A.cohMapIso F Q').hom.H i)
      (cast (congrArg (fun R => ((((A.map F).coh R).H i : Type _))) h) x)
    = cast (congrArg (fun R => (((A.coh (F.op ⋙ R)).H i : Type _))) h)
        ((A.cohMapIso F Q).hom.H i x) := by
  cases h
  rfl

universe u

lemma cast_symm_cast {α β : Sort u} (h : α = β) (x : α) :
    cast h.symm (cast h x) = x := by
  cases h
  rfl

set_option maxHeartbeats 4000000 in
lemma openViewDR_mapN (x : (Y.map Z).HN i) :
    openViewDR Z Y i (Y.mapN Z i x) =
      Piece.pin Z Y i (Geo.N (Qpbar p)) x := by
  rw [openViewDR_apply]
  rw [openView_apply]
  let Q := coeffs (ofSFT (Sp (Qpbar p)))
  let hN := openView_N_eq p
  let hDR := LogFam.DR_eq (Z ⋙ ofSFT (Sp (Qpbar p)))
  let eCell : ((((Y.map Z).coh (N (Qpbar p))).H i : Type _)) =
      ((((Y.map Z).coh Q.Rsections).H i : Type _)) :=
    congrArg (fun R => (((Y.map Z).coh R).H i : Type _)) hN
  let y := cast eCell x
  have hpre_eq : Q.hpre Z Y i y =
      cast (congrArg (fun R => (((Y.coh (Z.op ⋙ R)).H i : Type _))) hN)
        (Y.mapN Z i x) := by
    dsimp [y, eCell, Q]
    rw [show Q.hpre Z Y i (cast _ x) = (Y.cohMapIso Z Q.Rsections).hom.H i (cast _ x) from rfl]
    rw [cohMapIso_cast_apply Y Z (i := i) (Q := N (Qpbar p)) (Q' := Q.Rsections) hN x]
    rw [show (Y.cohMapIso Z (N (Qpbar p))).hom.H i x = Y.mapN Z i x from rfl]
  let e1 : (((Y.coh (DR (Z ⋙ ofSFT (Sp (Qpbar p))))).H i : Type _)) =
      (((coeffs (openUnits Z)).hcell Y i : Type _)) :=
    congrArg (fun F => (((Y.coh F).H i : Type _))) hDR
  let e2 : (((coeffs (openUnits Z)).hcell Y i : Type _)) =
      (((Q.pre Z).hcell Y i : Type _)) :=
    congrArg (fun C => ((C.hcell Y i : Type _))) (openView_coeffs_reindex Z)
  have hcast_eq : cast e2 (cast e1 (Y.mapN Z i x)) = Q.hpre Z Y i y := by
    apply eq_of_heq
    have h1 : HEq (cast e2 (cast e1 (Y.mapN Z i x))) (Y.mapN Z i x) :=
      (cast_heq e2 _).trans (cast_heq e1 _)
    have h2 : HEq (Q.hpre Z Y i y) (Y.mapN Z i x) :=
      (heq_of_eq hpre_eq).trans (cast_heq _ _)
    exact h1.trans h2.symm
  rw [show cast e2 (cast e1 (Y.mapN Z i x)) = Q.hpre Z Y i y from hcast_eq]
  rw [Piece.view_hpre Z Y i Q y]
  have hpin : Piece.pin Z Y i Q.Rsections y =
      cast (openView_N_hcell Z Y i) (Piece.pin Z Y i (N (Qpbar p)) x) := by
    have := cohMapIso_cast_apply Y Z (i := i) (Q := N (Qpbar p))
      (Q' := Q.Rsections) hN x
    exact this
  rw [hpin]
  exact cast_symm_cast (openView_N_hcell Z Y i) (Piece.pin Z Y i (N (Qpbar p)) x)

/-- The map of cohomology on the diagram to the de Rham group. -/
def openClass :
    (coeffs (openUnits Z)).hcell Y i →+ (Y.map Z).HD i :=
  ((Y.map Z).fromN i).toAddMonoidHom.comp
    ((Piece.pin Z Y i _).symm.toAddMonoidHom.comp
      (openView Z Y i).toAddMonoidHom)

/-- The same map with the DR-facing domain used by `Cell.mapN`. -/
def openClassDR :
    (((Y.coh (DR (Z ⋙ ofSFT (Sp (Qpbar p))))).H i : Type _)) →+ (Y.map Z).HD i :=
  ((Y.map Z).fromN i).toAddMonoidHom.comp
    ((Piece.pin Z Y i _).symm.toAddMonoidHom.comp
      (openViewDR Z Y i).toAddMonoidHom)

lemma openClassDR_apply (x) :
    openClassDR Z Y i x =
      (Y.map Z).fromN i ((Piece.pin Z Y i (N (Qpbar p))).symm (openViewDR Z Y i x)) :=
  rfl

open Piece Deligne

lemma openClass_apply (x) :
    openClass Z Y i x =
      (Y.map Z).fromN i ((pin Z Y i (N (Qpbar p))).symm (openView Z Y i x)) :=
  rfl

lemma pin_openClass (x) :
    pin Z Y i (dR (Qpbar p)) (openClass Z Y i x) =
      map Z Y i (dRunit (Qpbar p)) (openView Z Y i x) := by
  rw [openClass_apply, Cell.fromN_apply, ← map_pin, AddEquiv.apply_symm_apply]

lemma openClass_cast_eq_DR
    (x : (((Y.coh (DR (Z ⋙ ofSFT (Sp (Qpbar p))))).H i : Type _))) :
    openClass Z Y i
        (cast (congrArg (fun F => (((Y.coh F).H i : Type _)))
          (LogFam.DR_eq (Z ⋙ ofSFT (Sp (Qpbar p))))) x)
      = openClassDR Z Y i x := by
  rw [openClass_apply, openClassDR_apply, ← openViewDR_apply]

variable (X : J ⥤ SNC (Qpbar p))

lemma pin_snClass (x) :
    pin (X ⋙ openF p) Y i (dR (Qpbar p)) (snClass X Y i x) =
      map X Y i (LogToD (Qpbar p)) (snView X Y i x) :=
  pin_record ..

abbrev snJ : openUnits (X ⋙ openF p) ⟶ X ⋙ snF p :=
  Functor.whiskerLeft X (SnPair.logJNat _)

lemma snJ_coeff_arrow :
    (DMap.ofHom (snJ X)).coeffArrow =
      (DMap.ofHom (SnPair.logJNat (Sp (Qpbar p)))).coeffArrow.pre X := by
  rw [← DMap.coeffArrow_whisker]
  rfl

set_option maxHeartbeats 2000000 in
lemma snJ_hcell (x : (coeffs (X ⋙ snF p)).hcell Y i) :
    (DMap.ofHom (snJ X)).coeffArrow.hcell Y i x =
      ((DMap.ofHom (SnPair.logJNat (Sp (Qpbar p)))).coeffArrow.pre X).hcell Y i x :=
  congrArg (fun u => u.hcell Y i x) (snJ_coeff_arrow X)

lemma cast_snView_dom_apply (x : (coeffs (X ⋙ snF p)).hcell Y i) :
    cast (congrArg (fun C => (C.hcell Y i : Type _)) (snView_coeffs X)) x = x := by
  apply cast_eq

set_option maxHeartbeats 1000000 in
lemma LogOpen_eq_dr :
    LogOpen (Qpbar p) =
      (DMap.ofHom (SnPair.logJNat (Sp (Qpbar p)))).dr := rfl

set_option maxHeartbeats 1000000 in
lemma pieceMap_dr_heq_apply {J' I : Type*} [Category* J'] [Category* I]
    {S T : LogSch} {F : I ⥤ LogFam S} {G : I ⥤ LogFam T} {u : S ⟶ T}
    (f : DMap F G u) (Xc : J' ⥤ I) (Yc : Cell J') (iv : ℤ)
    {x : Piece.H Xc Yc iv (DR G)} {x' : Piece.H Xc Yc iv ((coeffs G).Rsections)}
    (h : HEq x x') :
    HEq (Piece.map Xc Yc iv f.dr x) (Piece.map Xc Yc iv f.coeffArrow.rg x') := by
  refine DMap.of_rg (f := f)
    (α := RingHom.id (T.X.𝒪.Sections)) (β := RingHom.id (S.X.𝒪.Sections))
    (P := fun G' F' _ _ nat =>
      ∀ (x : Piece.H Xc Yc iv G') (x' : Piece.H Xc Yc iv ((coeffs G).Rsections)),
        HEq x x' → HEq (Piece.map Xc Yc iv nat x) (Piece.map Xc Yc iv f.coeffArrow.rg x')) ?_ x x' h
  intro x x' hxx
  have hx : x = x' := eq_of_heq hxx
  subst hx
  exact HEq.rfl

set_option maxHeartbeats 4000000 in
lemma openView_snJ_raw (x : (coeffs (X ⋙ snF p)).hcell Y i) :
    Piece.view (X ⋙ openF p) Y i (coeffs (ofSFT (Sp (Qpbar p))))
        (((DMap.ofHom (SnPair.logJNat (Sp (Qpbar p)))).coeffArrow.pre X).hcell Y i x)
      = Piece.map X Y i
          (DMap.ofHom (SnPair.logJNat (Sp (Qpbar p)))).coeffArrow.rg
          (Piece.view X Y i (coeffs (snF p)) x) :=
  Piece.view_over X Y i (openF p)
    (P := coeffs (snF p)) (Q := coeffs (ofSFT (Sp (Qpbar p))))
    (DMap.ofHom (SnPair.logJNat (Sp (Qpbar p)))).coeffArrow x

set_option maxHeartbeats 4000000 in
lemma openView_snJ_lhs_cast (x : (coeffs (X ⋙ snF p)).hcell Y i) :
    openView (X ⋙ openF p) Y i
        ((DMap.ofHom (snJ X)).coeffArrow.hcell Y i x)
      = cast (openView_N_hcell (X ⋙ openF p) Y i).symm
          (Piece.view (X ⋙ openF p) Y i (coeffs (ofSFT (Sp (Qpbar p))))
            (((DMap.ofHom (SnPair.logJNat (Sp (Qpbar p)))).coeffArrow.pre X).hcell Y i x)) := by
  rw [snJ_hcell (X := X) (Y := Y) (i := i) x]
  rw [openView_apply (Z := X ⋙ openF p) (Y := Y) (i := i)]
  have hc : cast (congrArg (fun C => (C.hcell Y i : Type _)) (openView_coeffs_reindex (X ⋙ openF p)))
      (((DMap.ofHom (SnPair.logJNat (Sp (Qpbar p)))).coeffArrow.pre X).hcell Y i x)
      = ((DMap.ofHom (SnPair.logJNat (Sp (Qpbar p)))).coeffArrow.pre X).hcell Y i x :=
    cast_openView_dom_apply (X ⋙ openF p) Y i _
  rw [hc]

set_option maxHeartbeats 4000000 in
lemma openView_snJ_rhs_cast (x : (coeffs (X ⋙ snF p)).hcell Y i) :
    Piece.map X Y i (LogOpen (Qpbar p)) (snView X Y i x)
      = cast (openView_N_hcell (X ⋙ openF p) Y i).symm
          (Piece.map X Y i
            (DMap.ofHom (SnPair.logJNat (Sp (Qpbar p)))).coeffArrow.rg
            (Piece.view X Y i (coeffs (snF p)) x)) := by
  rw [LogOpen_eq_dr]
  rw [snView_apply (X := X) (Y := Y) (i := i) x]
  rw [cast_snView_dom_apply (p := p) (X := X) (Y := Y) (i := i) x]
  let f0 := DMap.ofHom (SnPair.logJNat (Sp (Qpbar p)))
  let eLog := congrArg (fun F => (Piece.H X Y i F : Type _)) (snView_Log_eq p)
  have hxx : HEq
      (cast eLog.symm (Piece.view X Y i (coeffs (snF p)) x))
      (Piece.view X Y i (coeffs (snF p)) x) :=
    cast_heq eLog.symm _
  have hres := pieceMap_dr_heq_apply (f := f0) X Y i hxx
  exact (eq_cast_iff_heq (e := (openView_N_hcell (X ⋙ openF p) Y i).symm)).mpr hres

set_option maxHeartbeats 4000000 in
lemma openView_snJ (x : (coeffs (X ⋙ snF p)).hcell Y i) :
    openView (X ⋙ openF p) Y i ((DMap.ofHom (snJ X)).coeffArrow.hcell Y i x) =
      map X Y i (LogOpen (Qpbar p)) (snView X Y i x) := by
  rw [openView_snJ_lhs_cast (p := p) (X := X) (Y := Y) (i := i) x]
  rw [openView_snJ_rhs_cast (p := p) (X := X) (Y := Y) (i := i) x]
  have hraw := openView_snJ_raw (p := p) (X := X) (Y := Y) (i := i) x
  exact congrArg (fun z =>
    cast (openView_N_hcell (X ⋙ openF p) Y i).symm z) hraw

attribute [local irreducible] DiffSpace.derived LogFam.space LogFam.Map.space

lemma snClass_open (x) :
    openClass (X ⋙ openF p) Y i ((DMap.ofHom (snJ X)).coeffArrow.hcell Y i x) =
      snClass X Y i x := by
  apply (pin _ Y i (dR (Qpbar p))).injective
  rw [pin_openClass, pin_snClass, openView_snJ, LogToD, map_comp]
  rfl

lemma hcell_split {S : LogSch} {F G : J ⥤ LogFam S}
    (η : F ⟶ G) (ε : G ⟶ F) (e : η ≫ ε = 𝟙 _) (x) :
    (DMap.ofHom η).coeffArrow.hcell Y i ((DMap.ofHom ε).coeffArrow.hcell Y i x) = x := by
  have h : (DMap.ofHom η).coeffArrow.comp (DMap.ofHom ε).coeffArrow =
      .id _ := by
    rw [← DMap.coeffArrow_comp, ← DMap.coeffArrow_id]
    exact DMap.coeffArrow_congr _ _ fun j => congrArg (fun u => ((DMap.ofHom u).app j).hom) e
  rw [← AddMonoidHom.comp_apply, ← Coeffs.Arrow.hcell_comp, h, Coeffs.Arrow.hcell_id]; rfl

variable (hs : ∀ j, Smooth (Z.obj j).π) (hp : ∀ j, IsProjective (Z.obj j).π)

@[implicit_reducible]
def projective (hs : ∀ j, Smooth (Z.obj j).π) (hp : ∀ j, IsProjective (Z.obj j).π) :
    J ⥤ SNC (Qpbar p) where
  obj j := SnPair.compact (Z.obj j)
  map f := SnPair.compactMap (Z.map f)
  map_id j := SnPair.Hom.ext (Z.map_id j)
  map_comp f g := SnPair.Hom.ext (Z.map_comp f g)

abbrev forgetProjective : projective Z hs hp ⋙ snF p ⟶ openUnits Z :=
  Functor.whiskerLeft (projective Z hs hp) (SnPair.logForgetNat _)

lemma split_projective :
    snJ (projective Z hs hp) ≫ forgetProjective Z hs hp = (𝟙 (openUnits Z)) :=
  NatTrans.ext (funext fun j =>
    ((projective Z hs hp).obj j).logJ_logForget.trans ((ofSFT _).map_id _))

lemma projective_open (x) :
    snClass (projective Z hs hp) Y i ((DMap.ofHom (forgetProjective Z hs hp)).coeffArrow.hcell Y i x)
      = openClass Z Y i x :=
  (snClass_open Y i (projective Z hs hp) _).symm.trans
    (congrArg (openClass Z Y i) (hcell_split Y i _ _ (split_projective Z hs hp) x))

end Period

open Period

lemma PP.ticket (pp : PP) [pp.Model]
    {p : ℕ} [Fact p.Prime] {J : Type} [SmallCategory J]
    {Z : J ⥤ SchFT (Qpbar p)} {Y : Cell J} {i : ℤ} {M : J ⥤ LogSch}
    {B : Type} [CommRing B] {c : LogSch.DChart (Prelog.units B).bundle M} {α : B →+* W p}
    {m : total (openUnits Z) ⟶ M} {l : LogCenters (Z ⋙ arith p) .small M}
    (hs : ∀ j, Smooth (Z.obj j).π) (hp : ∀ j, IsProjective (Z.obj j).π)
    (sq : ∀ j, (m.app j).hom = l.inc j) {hm : OverModel c α m} (hl : OverCenter c α l)
    {L : ℕ} {x} {y} (r : hm.Agrees (permits_units Z) L x y) :
    Ticket pp L hl (openClass Z Y i x) y := by
  rw [← projective_open Z Y i hs hp]
  refine Model.sn (X := projective Z hs hp) (l := l) ?_ hl
    (r.pre (permits_sn (projective Z hs hp)) (forgetProjective Z hs hp))
  intro j
  change 𝟙 _ ≫ 𝟙 _ ≫ (m.app j).hom = l.inc j
  rw [Category.id_comp, Category.id_comp, sq]

end OAI.NumberTheory.Transcendence.Deep
