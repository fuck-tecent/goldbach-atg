import Mathlib
import ma10_bridge
import ma20_literal_encoding
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Pricing

/-!
# MA20 Item 160: the absolute value for the literal character encoding

The `Pressure/Sector` price structures require a **nonarchimedean** absolute
value: `FlexPrice.ultra : IsNonarchimedean v` is a *field* of `FlexPrice`
(`Price/Defs.lean:39`), `Price` extends `FlexPrice` (`:54`), and
`PlanePrice v = Price Flat.width v` (`:68`).  So an archimedean `v` — in
particular the complex modulus — admits no `PlanePrice` at all, and the "both
cases are in scope" reading of MA20 §2 is wrong: only nonarchimedean `v` is
admissible.

For the literal character coefficients `D_χ`, `conj P_χ ∈ ℂ` there is no
canonical nontrivial nonarchimedean absolute value on `ℂ` that reflects their
arithmetic content (the coordinates contain `Λ(r) = log p`, which is
transcendental), and the standard complex absolute value is archimedean.  The
natural choice is therefore the trivial absolute value `trivAV ℂ` on `K = ℂ`,
which is also the valuation of the library's own `ColdPrice`
(`Price/Defs.lean:74`).

This file records the choice and the resulting score/budget form:

* `literalAV`: the trivial absolute value on `ℂ`;
* `literalAV_isNonarchimedean`: it is nonarchimedean;
* `literalAV_eq_one_of_ne_zero`: every nonzero multiplier has absolute value `1`;
* `literalAV_log_eq_zero_of_ne_zero`: hence the valuation term `Real.log (v u)`
  in the diagonal budget law is `0`;
* `diagonal_budget_of_literalAV`: under `literalAV`, the diagonal budget
  hypothesis reduces to the pure score inequality `b.score e ≤ a.score d + η`;
* `kernel_multiplier_literalAV`: the kernel multiplier bound `v (φ x) ≤ 1` holds
  automatically for every semiring hom `φ`, so no p-adic integrality input is
  needed and the Dwork/Artin–Hasse machinery is not used;
* `val_smul_literalAV`, `cost_smul_literalAV`: scaling by a nonzero scalar is
  free, so the price never sees coefficient magnitude — this is why the
  transcendental `log p` coordinates cost nothing;
* `cost_scaleCoeff_literalAV`, `rate_scaleCoeff_literalAV`,
  `pressure_scaleCoeff_literalAV`: uniformly scaling the coefficients of a graded
  array leaves every sector cost, every rate, and the pressure unchanged;
* `pressure_diagonal_literalAV`, `pressure_diagonal_literalAV_zero_score`,
  `pressure_kernel_literalAV`: the discharged sector calculus
  (`Pressure/Sector/Proof.lean`) instantiated at `PlanePrice literalAV`, with the
  valuation and integrality hypotheses discharged;
* `literalCharArray_score_eq_zero`, `literalCharArray_rate_eq`,
  `literalCharArray_cost_scaleCoeff`, `literalCharArray_diagonal_free`: the same
  forms for the Item 159 literal character array, whose score is `0`.

No concrete price `p : PlanePrice literalAV` is constructed here, and no pressure
bound, rate estimate, or Type-II estimate is claimed; those are Items 161 and 162.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
open B1B1Port.MA10

namespace B1B1Port.MA20

noncomputable section

/-- The absolute value chosen for the literal character encoding: the trivial
(nonarchimedean) absolute value on `ℂ`. -/
abbrev literalAV : AbsoluteValue ℂ ℝ := trivAV ℂ

lemma literalAV_eq_trivAV : literalAV = trivAV ℂ := rfl

lemma literalAV_isNonarchimedean : IsNonarchimedean literalAV :=
  trivAV_ultra ℂ

lemma literalAV_apply (x : ℂ) : literalAV x = if x = 0 then 0 else 1 :=
  trivAV_apply x

lemma literalAV_eq_one_of_ne_zero {x : ℂ} (hx : x ≠ 0) : literalAV x = 1 :=
  trivAV_eq_one hx

lemma literalAV_le_one (x : ℂ) : literalAV x ≤ 1 :=
  trivAV_le_one x

lemma literalAV_log_eq_zero_of_ne_zero {x : ℂ} (hx : x ≠ 0) :
    Real.log (literalAV x) = 0 := by
  rw [literalAV_eq_one_of_ne_zero hx, Real.log_one]

/-- The diagonal budget hypothesis of `Graded.Laws.diagonal` with the trivial
absolute value: the log-valuation term vanishes on every nonzero multiplier. -/
lemma diagonal_budget_of_literalAV {α : Type} {u : α → ℂ}
    {scoreB scoreA : α → ℝ} {η : ℝ}
    (h : ∀ e, u e ≠ 0 → scoreB e ≤ scoreA e + η) :
    ∀ e, u e ≠ 0 →
      scoreB e + Real.log (literalAV (u e)) ≤ scoreA e + η := by
  intro e he
  rw [literalAV_log_eq_zero_of_ne_zero he, add_zero]
  exact h e he

/-- Under `literalAV`, the kernel multiplier bound `v (φ x) ≤ 1` is automatic. -/
lemma kernel_multiplier_literalAV {R : Type} [Semiring R] (φ : R →+* ℂ) (x : R) :
    literalAV (φ x) ≤ 1 :=
  literalAV_le_one _

/-- The library's cold-price pricing construction uses exactly the trivial
absolute value `literalAV` on `ℂ`. -/
lemma coldPrice_pricing_v (P : ColdPrice ℂ) :
    (P.pricing).v = literalAV := rfl

/-! ## Coefficient magnitude is free -/

/-- Under `literalAV`, scaling a tensor by a nonzero scalar costs nothing: the
price sees placement only, never coefficient magnitude. -/
lemma val_smul_literalAV {S : Type} (p : FlexPrice S literalAV) {X : Type} [Finite X]
    (L : Layout S X) {c : ℂ} (hc : c ≠ 0) (T : X → ℂ) :
    p.val L (c • T) = p.val L T := by
  rw [p.val_smul, literalAV_eq_one_of_ne_zero hc, logBot_one, zero_add]

/-- The same for the price of a tensor presented by a view. -/
lemma cost_smul_literalAV (p : PlanePrice literalAV) {X : Type} [Finite X]
    (V : View Plane X) {c : ℂ} (hc : c ≠ 0) (T : X → ℂ) :
    p.cost V (c • T) = p.cost V T := by
  rw [p.cost_smul, literalAV_eq_one_of_ne_zero hc, logBot_one, zero_add]

/-- Uniform coefficient scaling of a graded array. -/
def scaleCoeff {L X I : Type} (a : Graded ℂ L X I) (c : ℂ) : Graded ℂ L X I :=
  { a with coeff := fun l d => c * a.coeff l d }

lemma scaleCoeff_sector {L X I : Type} (a : Graded ℂ L X I) (c : ℂ) (n : ℕ)
    (d : Deg X I) (z : (Fin n → L) × Word n d) :
    (scaleCoeff a c).sector n d z = c ^ n * a.sector n d z := by
  change (∏ i : Fin n, (c * a.coeff (z.1 i) (z.2 i))) =
    c ^ n * ∏ i : Fin n, a.coeff (z.1 i) (z.2 i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma scaleCoeff_sector_fun {L X I : Type} (a : Graded ℂ L X I) (c : ℂ) (n : ℕ)
    (d : Deg X I) :
    (scaleCoeff a c).sector n d = (c ^ n) • a.sector n d := by
  funext z
  simp [scaleCoeff_sector, Pi.smul_apply]

lemma scaleCoeff_sectorView {L X I : Type} [Finite X] [Finite I] (a : Graded ℂ L X I)
    (c : ℂ) (n : ℕ) (d : Deg X I) :
    (scaleCoeff a c).sectorView n d = a.sectorView n d := rfl

/-- Under `literalAV`, uniformly scaling the coefficients of a graded array by a
nonzero scalar leaves every sector cost unchanged. -/
theorem cost_scaleCoeff_literalAV {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a : Graded ℂ L X I) {c : ℂ} (hc : c ≠ 0)
    (n : ℕ) (d : Deg X I) :
    (scaleCoeff a c).cost p n d = a.cost p n d := by
  unfold Graded.cost
  rw [scaleCoeff_sectorView, scaleCoeff_sector_fun]
  exact cost_smul_literalAV p (a.sectorView n d) (pow_ne_zero n hc) (a.sector n d)

/-- ... and therefore every sector rate. -/
theorem rate_scaleCoeff_literalAV {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a : Graded ℂ L X I) {c : ℂ} (hc : c ≠ 0)
    (n : ℕ) (d : Deg X I) :
    (scaleCoeff a c).rate p n d = a.rate p n d := by
  unfold Graded.rate
  rw [cost_scaleCoeff_literalAV p a hc n d]
  rfl

/-- ... and the pressure. -/
theorem pressure_scaleCoeff_literalAV {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a : Graded ℂ L X I) {c : ℂ} (hc : c ≠ 0) :
    (scaleCoeff a c).pressure p = a.pressure p := by
  have hsec : ∀ n d, (scaleCoeff a c).sector n d ≠ 0 ↔ a.sector n d ≠ 0 := by
    intro n d
    constructor
    · intro h h0
      exact h (funext fun z => by simp [scaleCoeff_sector, congrFun h0 z])
    · intro h h0
      refine h (funext fun z => ?_)
      have hz : c ^ n * a.sector n d z = 0 := by
        simpa [scaleCoeff_sector] using congrFun h0 z
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero n hc)
  unfold Graded.pressure
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun hn => iSup_le fun d => iSup_le fun hs => ?_
    have hr : (scaleCoeff a c).rate p n d = a.rate p n d :=
      rate_scaleCoeff_literalAV p a hc n d
    refine (congrArg (fun x : ℝ => (x : EReal)) hr).trans_le ?_
    exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le d
      (le_iSup_of_le ((hsec n d).mp hs) le_rfl)))
  · refine iSup_le fun n => iSup_le fun hn => iSup_le fun d => iSup_le fun hs => ?_
    have hr : (scaleCoeff a c).rate p n d = a.rate p n d :=
      rate_scaleCoeff_literalAV p a hc n d
    refine (congrArg (fun x : ℝ => (x : EReal)) hr.symm).trans_le ?_
    exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le d
      (le_iSup_of_le ((hsec n d).mpr hs) le_rfl)))

/-! ## The discharged sector calculus at `literalAV` -/

/-- `Graded.Laws.diagonal` at `v = literalAV`: the valuation term vanishes, so the
budget hypothesis is the pure score inequality. -/
theorem pressure_diagonal_literalAV {L X I Y J : Type} [Finite L] [Finite X] [Finite I]
    [Finite Y] [Finite J] (p : PlanePrice literalAV)
    (a : Graded ℂ L X I) (b : Graded ℂ L Y J)
    (r : Deg Y J ≃+ Deg X I) (u : Deg X I → ℂ)
    (hu : a.degreeView.Pure u)
    (hr : b.degreeView = a.degreeView.comap r)
    (hl : b.label.center ≤ a.label.center)
    (hcoeff : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
    {η : ℝ} (hscore : ∀ e, u (r e) ≠ 0 → b.score e ≤ a.score (r e) + η) :
    b.pressure p ≤ a.pressure p + η := by
  refine (Graded.law.press p).diagonal a b r u hu hr hl hcoeff (fun e he => ?_)
  rw [literalAV_log_eq_zero_of_ne_zero he, add_zero]
  exact hscore e he

/-- With zero scores on both sides, the diagonal law applies with `η = 0`: under
`literalAV` a diagonal transform of a zero-score array pays nothing. -/
theorem pressure_diagonal_literalAV_zero_score {L X I Y J : Type} [Finite L] [Finite X]
    [Finite I] [Finite Y] [Finite J] (p : PlanePrice literalAV)
    (a : Graded ℂ L X I) (b : Graded ℂ L Y J)
    (r : Deg Y J ≃+ Deg X I) (u : Deg X I → ℂ)
    (hu : a.degreeView.Pure u)
    (hr : b.degreeView = a.degreeView.comap r)
    (hl : b.label.center ≤ a.label.center)
    (hcoeff : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
    (ha : a.score = 0) (hb : b.score = 0) :
    b.pressure p ≤ a.pressure p := by
  have h := pressure_diagonal_literalAV p a b r u hu hr hl hcoeff (η := 0)
    (fun e _ => by simp [ha, hb])
  simpa using h

/-- `Graded.Laws.kernel` at `v = literalAV`: the integrality hypothesis
`∀ x, v (φ x) ≤ 1` is automatic, so no p-adic integrality input is needed. -/
theorem pressure_kernel_literalAV {L X I Y J : Type} [Finite L] [Finite X] [Finite I]
    [Finite Y] [Finite J] (p : PlanePrice literalAV)
    (a : Graded ℂ L X I) (b : Graded ℂ L Y J)
    {R : Type} [CommSemiring R] (φ : R →+* ℂ)
    (U : L → Deg X I → Deg Y J → R)
    (hl : b.label.center ≤ a.label.center)
    (hp : (a.label.center.prod (a.degreeView.prod b.degreeView)).Pure
      (fun z => U z.1 z.2.1 z.2.2))
    (hfin : ∀ l e, (Function.support (fun d => a.coeff l d * φ (U l d e))).Finite)
    (hcoeff : ∀ l e, b.coeff l e = ∑ᶠ d, a.coeff l d * φ (U l d e))
    {η : ℝ} (hscore : ∀ l d e, a.coeff l d * φ (U l d e) ≠ 0 → b.score e ≤ a.score d + η) :
    b.pressure p ≤ a.pressure p + η :=
  (Graded.law.press p).kernel a b φ (fun x => kernel_multiplier_literalAV φ x) U hl hp
    hfin hcoeff hscore

/-! ## The literal character array of Item 159 -/

/-- The Item 159 literal character array carries zero score. -/
theorem literalCharArray_score_eq_zero (U N : ℕ) : (literalCharArray U N).score = 0 := rfl

/-- With `literalAV` and the zero score of the Item 159 array, the sector rate is
the bare price per copy. -/
theorem literalCharArray_rate_eq (U N : ℕ) (p : PlanePrice literalAV) (n : ℕ)
    (d : Deg Unit Unit) :
    (literalCharArray U N).rate p n d =
      ((literalCharArray U N).cost p n d).unbotD 0 / n := by
  unfold Graded.rate
  simp [literalCharArray_score_eq_zero]

/-- Scaling the coefficients of the literal character array is free: the price
never sees the transcendental `log p` coordinates. -/
theorem literalCharArray_cost_scaleCoeff (U N : ℕ) (p : PlanePrice literalAV) {c : ℂ}
    (hc : c ≠ 0) (n : ℕ) (d : Deg Unit Unit) :
    (scaleCoeff (literalCharArray U N) c).cost p n d = (literalCharArray U N).cost p n d :=
  cost_scaleCoeff_literalAV p (literalCharArray U N) hc n d

/-- Any zero-score diagonal image of the literal character array has pressure at
most that of the array itself: with `literalAV` the diagonal transform is free. -/
theorem literalCharArray_diagonal_free (U N : ℕ) (p : PlanePrice literalAV)
    {Y J : Type} [Finite Y] [Finite J]
    (b : Graded ℂ (CharAtomIdx N) Y J)
    (r : Deg Y J ≃+ Deg Unit Unit) (u : Deg Unit Unit → ℂ)
    (hu : (literalCharArray U N).degreeView.Pure u)
    (hr : b.degreeView = (literalCharArray U N).degreeView.comap r)
    (hl : b.label.center ≤ (literalCharArray U N).label.center)
    (hcoeff : ∀ l e, b.coeff l e = (literalCharArray U N).coeff l (r e) * u (r e))
    (hb : b.score = 0) :
    b.pressure p ≤ (literalCharArray U N).pressure p := by
  have h := pressure_diagonal_literalAV_zero_score p (literalCharArray U N) b r u hu hr hl
    hcoeff (literalCharArray_score_eq_zero U N) hb
  simpa using h

end

end B1B1Port.MA20
