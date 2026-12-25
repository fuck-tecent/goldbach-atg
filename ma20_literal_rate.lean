import Mathlib
import ma10_bridge
import ma20_literal_encoding
import ma20_literal_valuation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Rate
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Pricing

/-!
# MA20 Item 161: sector rate and pressure of the literal character encoding

For the bare literal character array of Item 159 (`literalCharArray U N`, with label view `⊥`,
placements `row = tap = 0`, and score `0`) and **any** price `p : PlanePrice literalAV`, the sector
calculus determines the rate and the pressure exactly:

* `pressure_literalCharArray_le_unitSource`: the discharged `Laws.kernel_copy`
  (`Pressure/Sector/Proof.lean`) bounds the pressure of the literal array by that of the degree-free
  unit source `unitSource N`;
* `pressure_unitSource_eq`: `Laws.finite` turns the degree-free source into an ordinary price, and
  `Price.cost_atom` evaluates it — with `literalAV` every entry has value `1`, so the price is
  `logBot 1 = 0` and the source pressure is `0`;
* `literalCharArray_pressure_le_zero`, `literalCharArray_rate_eq_zero`,
  `literalCharArray_cost_eq_zero`: the pressure is at most `0`; combined with `Price.cost_nonneg` on
  nonzero sectors, every nonzero sector has cost `0` and rate `0`;
* `literalCharArray_pressure_eq_zero`: a one-copy sector at the unit label is nonzero, so the
  pressure is exactly `0`.

So for this encoding the calculus does **not** fail: it gives the exact value `0`. The consequence
for the route is that `0` is the borderline case — a strict gain needs a score slack (`η > 0`) or
nontrivial placements, which is what Items 161–162 must still supply.

No concrete price `p : PlanePrice literalAV` is constructed, and no Type-II estimate is claimed.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
open B1B1Port.MA10

namespace B1B1Port.MA20

noncomputable section
open scoped Classical

/-! ## A degree-free unit source -/

instance : Subsingleton (Deg Empty Empty) :=
  ⟨fun _ _ => Prod.ext (Finsupp.ext fun x => x.elim) (Finsupp.ext fun i => i.elim)⟩

/-- A `finsum` over a subsingleton type is its value at any point. -/
lemma finsum_subsingleton {α β : Type*} [Subsingleton α] [AddCommMonoid β] (a : α) (f : α → β) :
    ∑ᶠ x : α, f x = f a :=
  finsum_eq_single f a (fun b hb => False.elim (absurd (Subsingleton.elim b a) hb))

/-- The degree-free unit source: one label leg, no degree legs, all coefficients `1`. Its pressure
is an ordinary price by `Laws.finite`. -/
def unitSource (N : ℕ) : Graded ℂ (CharAtomIdx N) Empty Empty where
  label := ⊥
  row := Empty.elim
  tap := Empty.elim
  score := 0
  coeff := fun _ _ => 1

lemma unitSource_label_center_rel (N : ℕ) (s : Plane) (x y : CharAtomIdx N) :
    (unitSource N).label.center.rel s x y ↔ (s = 0 → x = y) := by
  simp [unitSource, View.rel_atom]

/-- The kernel producing the literal coefficients from the unit source, with the fresh leg carrying
the label. -/
def rateKernel (U N : ℕ) (l : CharAtomIdx N) (_ : Deg Empty Empty) (e : Deg Unit Unit)
    (j : CharAtomIdx N) : ℂ :=
  if j = l then (literalCharArray U N).coeff l e else 0

/-! ## The literal array is a kernel image of the unit source -/

/-- `Laws.kernel_copy` at `v = literalAV`: the literal character array is a kernel image of the
degree-free unit source, with no valuation or integrality cost and no score cost (`η = 0`). -/
theorem pressure_literalCharArray_le_unitSource (U N : ℕ) (p : PlanePrice literalAV) :
    (literalCharArray U N).pressure p ≤ (unitSource N).pressure p := by
  have h := (Graded.law.press p).kernel_copy (unitSource N) (literalCharArray U N)
    (RingHom.id ℂ) (fun x => kernel_multiplier_literalAV (RingHom.id ℂ) x)
    id ⊥ (fun _ _ _ _ => trivial) 0 id le_rfl (rateKernel U N)
    (by
      refine ⟨{0}, 1, fun i z =>
        if i = 0 then rateKernel U N z.1 z.2.1 z.2.2.1 z.2.2.2 else 1, ?_, ?_⟩
      · intro i
        by_cases hi : i = 0
        · subst hi
          intro x y h
          have h1 : x.1 = y.1 := ((unitSource_label_center_rel N 0 x.1 y.1).mp h.1) rfl
          have h3 : x.2.2.1 = y.2.2.1 := by
            have hC : (literalCharArray U N).degreeView.rel 0 x.2.2.1 y.2.2.1 := h.2.2.1
            rw [Graded.degreeView_rel] at hC
            obtain ⟨hd1, hd2⟩ := hC
            exact Prod.ext
              (Finsupp.ext fun u => by cases u; exact hd1 () rfl)
              (Finsupp.ext fun u => by cases u; exact hd2 () rfl)
          have h4 : x.2.2.2 = y.2.2.2 := ((View.rel_atom 0 0 x.2.2.2 y.2.2.2).mp h.2.2.2) rfl
          simp [rateKernel, h1, h3, h4]
        · intro x y _
          simp [hi]
      · intro z
        simp)
    (by
      intro l e j
      refine (Set.finite_singleton (0 : Deg Empty Empty)).subset (fun d _ => ?_)
      exact Subsingleton.elim d 0)
    (by
      intro l' e j
      let l₀ : {l : CharAtomIdx N // id l = l'} := ⟨l', rfl⟩
      have hinner : ∀ l : {l : CharAtomIdx N // id l = l'},
          (∑ᶠ d : Deg Empty Empty,
            (unitSource N).coeff (↑l) d * (RingHom.id ℂ) (rateKernel U N (↑l) d e j)) =
          (unitSource N).coeff (↑l) 0 * (RingHom.id ℂ) (rateKernel U N (↑l) 0 e j) :=
        fun l => finsum_subsingleton 0 _
      have houter :
          (∑ᶠ l : {l : CharAtomIdx N // id l = l'}, ∑ᶠ d : Deg Empty Empty,
            (unitSource N).coeff (↑l) d * (RingHom.id ℂ) (rateKernel U N (↑l) d e j)) =
          (unitSource N).coeff (↑l₀) 0 * (RingHom.id ℂ) (rateKernel U N (↑l₀) 0 e j) := by
        have hfib : Subsingleton {l : CharAtomIdx N // id l = l'} :=
          ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
        rw [finsum_subsingleton l₀ (fun l => ∑ᶠ d : Deg Empty Empty,
          (unitSource N).coeff (↑l) d * (RingHom.id ℂ) (rateKernel U N (↑l) d e j))]
        exact hinner l₀
      rw [houter]
      simp only [unitSource, rateKernel, RingHom.id_apply, id_eq, l₀, one_mul]
      by_cases h : l' = j
      · subst h
        simp
      · have h2 : j ≠ l' := fun h' => h h'.symm
        simp [h, h2])
    (η := 0)
    (by
      intro l d e j _
      simp [literalCharArray, unitSource])
  simpa using h

/-! ## The unit source has pressure `0` -/

/-- With `literalAV`, the price of the all-ones label tensor at the atom view is `logBot 1 = 0`. -/
lemma cost_ones_atom_eq_zero (N : ℕ) (p : PlanePrice literalAV) :
    p.cost (View.atom 0 (CharAtomIdx N)) (fun _ => (1 : ℂ)) = 0 := by
  rw [p.cost_atom 0 (fun _ : CharAtomIdx N => (1 : ℂ)) (none : CharAtomIdx N) (fun _ => le_rfl)]
  rw [literalAV_eq_one_of_ne_zero one_ne_zero, logBot_one]

/-- `Laws.finite` plus `cost_ones_atom_eq_zero`: the degree-free unit source has pressure `0`. -/
theorem pressure_unitSource_eq (N : ℕ) (p : PlanePrice literalAV) :
    (unitSource N).pressure p = 0 := by
  have hcoeff : (unitSource N).coeff ≠ 0 := by
    intro h
    have h1 := congrFun (congrFun h (none : CharAtomIdx N)) (0 : Deg Empty Empty)
    simp [unitSource] at h1
  rw [(Graded.law.press p).finite (unitSource N) hcoeff]
  have hlabel : (unitSource N).label.center = View.atom 0 (CharAtomIdx N) :=
    View.ext fun s x y => (unitSource_label_center_rel N s x y).trans
      (View.rel_atom 0 s x y).symm
  have hcost : p.cost (unitSource N).label.center (fun l => (unitSource N).coeff l 0) = 0 := by
    rw [hlabel]
    exact cost_ones_atom_eq_zero N p
  rw [hcost]
  simp

/-! ## Rate and pressure of the literal character array -/

/-- Under `literalAV` every nonzero tensor has nonnegative price, so a zero-score array can never
have a negative rate: `0` is the floor, and a strict gain needs a nonzero score. -/
theorem rate_nonneg_of_score_zero {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a : Graded ℂ L X I) (ha : a.score = 0)
    {n : ℕ} (hn : 0 < n) {d : Deg X I} (h : a.sector n d ≠ 0) :
    0 ≤ a.rate p n d := by
  have hexp : (a.sectorView n d).expand (a.sector n d) ≠ 0 := by
    intro h0
    have h1 : a.sector n d = 0 := ((a.sectorView_separates n d).expand_eq_zero _).mp h0
    exact h h1
  have hnn : 0 ≤ a.cost p n d := p.cost_nonneg (a.sectorView n d) hexp
  have hcost := a.cost_eq p hn h
  have hscore : a.score d = 0 := by simp [ha]
  rw [hcost, ← WithBot.coe_zero, WithBot.coe_le_coe, hscore, sub_zero] at hnn
  exact (mul_nonneg_iff_of_pos_left (Nat.cast_pos.mpr hn)).mp hnn

/-- The literal character array has pressure at most `0`. -/
theorem literalCharArray_pressure_le_zero (U N : ℕ) (p : PlanePrice literalAV) :
    (literalCharArray U N).pressure p ≤ 0 := by
  refine (pressure_literalCharArray_le_unitSource U N p).trans ?_
  rw [pressure_unitSource_eq N p]

/-- Every nonzero sector of the literal character array has rate `0`. -/
theorem literalCharArray_rate_eq_zero (U N : ℕ) (p : PlanePrice literalAV) {n : ℕ} (hn : 0 < n)
    {d : Deg Unit Unit} (h : (literalCharArray U N).sector n d ≠ 0) :
    (literalCharArray U N).rate p n d = 0 := by
  have hrate : (literalCharArray U N).rate p n d ≤ 0 :=
    EReal.coe_le_coe_iff.mp
      (((literalCharArray U N).rate_le_pressure p hn h).trans
        (literalCharArray_pressure_le_zero U N p))
  have hexp : ((literalCharArray U N).sectorView n d).expand
      ((literalCharArray U N).sector n d) ≠ 0 := by
    intro h0
    have h1 : (literalCharArray U N).sector n d = 0 :=
      (((literalCharArray U N).sectorView_separates n d).expand_eq_zero _).mp h0
    exact h h1
  have hnn : 0 ≤ (literalCharArray U N).cost p n d :=
    p.cost_nonneg ((literalCharArray U N).sectorView n d) hexp
  have hcost := (literalCharArray U N).cost_eq p hn h
  have hscore : (literalCharArray U N).score d = 0 := by simp [literalCharArray]
  rw [hcost, ← WithBot.coe_zero, WithBot.coe_le_coe, hscore, sub_zero] at hnn
  have hmul : (n : ℝ) * (literalCharArray U N).rate p n d = 0 :=
    le_antisymm (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hrate) hnn
  exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Every nonzero sector of the literal character array has cost `0`. -/
theorem literalCharArray_cost_eq_zero (U N : ℕ) (p : PlanePrice literalAV) {n : ℕ} (hn : 0 < n)
    {d : Deg Unit Unit} (h : (literalCharArray U N).sector n d ≠ 0) :
    (literalCharArray U N).cost p n d = 0 := by
  rw [(literalCharArray U N).cost_eq p hn h, literalCharArray_rate_eq_zero U N p hn h]
  simp [literalCharArray]

/-- A one-copy sector at the unit label and the base degree is nonzero. -/
lemma literalCharArray_sector_one_ne_zero (U N : ℕ) :
    (literalCharArray U N).sector 1 baseDeg ≠ 0 := by
  intro h0
  have h1 := congrFun h0
    (fun _ : Fin 1 => (none : CharAtomIdx N), (⟨fun _ => baseDeg, by simp⟩ : Word 1 baseDeg))
  simp [Graded.sector_apply, literalCharArray, bridgeA] at h1

/-- The pressure of the literal character array is exactly `0`. -/
theorem literalCharArray_pressure_eq_zero (U N : ℕ) (p : PlanePrice literalAV) :
    (literalCharArray U N).pressure p = 0 := by
  refine le_antisymm (literalCharArray_pressure_le_zero U N p) ?_
  have hsec := literalCharArray_sector_one_ne_zero U N
  have hrate := (literalCharArray U N).rate_le_pressure p Nat.zero_lt_one hsec
  rw [literalCharArray_rate_eq_zero U N p Nat.zero_lt_one hsec] at hrate
  simpa using hrate

end

end B1B1Port.MA20
