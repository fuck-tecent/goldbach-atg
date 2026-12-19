import Mathlib
import atg_type_ii
import ma10_bridge
import ma2_prime_power
import ma11b_grid_threshold
import OAI.NumberTheory.Transcendence.Tensor.Dual.Spec
import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerLocal

/-!
# MA2 §6: wire/triple `IsTarget` format and proximity — the proximity squeeze

This file formalizes the kernel-checkable core of the MA2 §6.2 no-go for the character-atom model.
It uses the library's own declarations, imported from the port:
`IsTarget` (`Tensor/Robust/Spec.lean`), `EntryLift`, `Atom`, `Multiplicity` (`Dual/Spec.lean`),
`splitPower`, `splitDot`, `PairVanishes` (`Dual/SplitPower.lean`) and `PairVanishes.far`
(`Dual/SplitPowerLocal.lean:145`).

* `Proximity.squeeze` / `Proximity.lt_half`: under the *numerical* hypotheses of
  `PairVanishes.far` together with the assembler's rate `θ ≤ 1/2` (`Multiplicity.lift`,
  `Dual/Spec.lean:65`), the closeness `‖Y i − a i‖ ≤ e^{H−P}` that a Goldbach application would
  have to supply forces

  ```text
  ‖Y i − a i‖ < e^{−H}·(card I)^{−2}·e^{−2F−8} < 1/2      for every coordinate i,
  ```

  so the atom is 0/1 (or 0/±1) to within `e^{−8}(card I)^{−2}` in every coordinate.  The vanishing
  hypothesis of `PairVanishes.far` is not used: the squeeze is a pure consequence of the budget and
  the closeness.
* `Proximity.int_coord`: a coordinate of the atom that is a rational integer must then be exactly
  the target value, hence `0` or `1` for a wire/triple target (`IsTarget.zero_or_one`).
* `Proximity.dirLeg`: in `PairVanishes.far` the direction leg is `Y − a`, so it must have all
  coordinates of norm `< 1/2`.
* `Achi_principal_exists_intCast`: the principal-character coordinate `A_{χ₀}(r)` of the MA2 §3
  atom is a rational integer, so the proximity forces `A_{χ₀}(r) ∈ {0,1}`
  (`charBaseAtom_proximity_principal`, identity lift) or `∈ {0,±1}`
  (`charBaseAtom_proximity_principal_lift`, general entry lift).
* `norm_star_Bchi_eq_one` and `charDirAtom_no_proximity`: the MA2 §3 direction coordinate
  `conj B_χ(s) = conj χ(s)` has norm exactly `1` at every admissible index, so the repaired
  character atom cannot satisfy the closeness at all — the `PairVanishes.far` mechanism cannot host
  the Goldbach pair.
* `literalDirLeg_no_proximity`: the same for the literal direction leg `conj P_χ` at `χ₀`, using
  the kernel-checked Bertrand bound `norm_Pchi_one_ge` (`ma11b_grid_threshold.lean`).
* `exists_isTarget_lift`: the `IsTarget` half of MA2 §6.2 is satisfiable — any target with a
  coordinate equal to `1` is read as a wire target by an entry lift — so the obstruction is the
  proximity, not the format.

Scope: nothing here is a `TP`-cheapness, house, or Type-II statement, and no statement about
`T_II(N)` is made.  The base-leg half (`charBaseAtom_proximity_principal`) reduces the proximity
obligation to the arithmetic statement `A_{χ₀}(r) ∈ {0,1}` for every prime power `r` of the format;
that statement is false for every tested `N` (`ma2_target_proximity.py`) and for all large `N`
(paper-level: an explicit `m` with `|a_m| ≥ 3`, `gcd(m,N)=1`, and prime powers `r` with
`⌈N/(2r)⌉ = m, m+1`).

Check with (from the repository root):

```text
lake env lean ma2_target_proximity.lean
```
-/

namespace B1B1Port.MA2Target

open scoped BigOperators
open B1B1Port.ATGTypeII B1B1Port.MA10 B1B1Port.MA2
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Dual

noncomputable section

/-! ## 1. Nonvanishing on a point forces the probe and the point to be nonzero -/

section

variable {I R : Type*} [Finite I] [CommRing R] {n : ℕ}

lemma exists_ne_zero_of_splitDot_ne_zero (hn : 0 < n) {f : (Fin n → I) → ℤ} {a b : I → R}
    (h : splitDot f 0 a b ≠ 0) : (∃ i, f i ≠ 0) ∧ (∃ i, a i ≠ 0) := by
  let : Fintype I := Fintype.ofFinite I
  have hf : ∃ i, f i ≠ 0 := by
    by_contra h0
    push Not at h0
    apply h
    simp [splitDot_zero, h0]
  have ha : ∃ i, a i ≠ 0 := by
    by_contra h0
    push Not at h0
    apply h
    rw [splitDot_zero]
    apply Finset.sum_eq_zero
    intro i _
    have hprod : (∏ k : Fin n, a (i k)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) ?_
      simp [h0]
    simp [hprod]
  exact ⟨hf, ha⟩

end

/-! ## 2. The proximity package and the squeeze -/

/-- The numerical hypotheses of the library's `PairVanishes.far`
(`Dual/SplitPowerLocal.lean:145`) that a Goldbach application would have to supply: nonvanishing of
the probe on the integral target `Y`, the budget `D + F + 4 + H < θ·P`, the assembler's rate
`θ ≤ 1/2` (`Multiplicity.lift`, `Dual/Spec.lean:65`), and the **closeness** `‖Y i − a i‖ ≤ e^{H−P}`
of the atom to the integral target.  The vanishing hypothesis `PairVanishes f θ a (Y − a)` of
`PairVanishes.far` is deliberately omitted: it is not needed for the squeeze. -/
structure Proximity (I : Type*) [Fintype I] (n : ℕ) (f : (Fin n → I) → ℤ) (θ : ℝ)
    (a : I → ℂ) (Y : I → ℤ) (D F H P : ℝ) : Prop where
  n_pos : 0 < n
  card : (Fintype.card I : ℝ) ≤ Real.exp D
  coeff : ∀ i, |(f i : ℝ)| ≤ Real.exp (F * n)
  target : ∀ i, |(Y i : ℝ)| ≤ Real.exp H
  nonvanish : splitDot f 0 Y 0 ≠ 0
  rate : θ ≤ 1 / 2
  P_nonneg : 0 ≤ P
  gain : D + F + 4 + H < θ * P
  close : ∀ i, ‖(Y i : ℂ) - a i‖ ≤ Real.exp (H - P)

namespace Proximity

variable {I : Type*} [Fintype I] {n : ℕ} {f : (Fin n → I) → ℤ} {θ : ℝ} {a : I → ℂ}
  {Y : I → ℤ} {D F H P : ℝ}

lemma F_nonneg (hp : Proximity I n f θ a Y D F H P) : 0 ≤ F := by
  obtain ⟨⟨i, hi⟩, _⟩ := exists_ne_zero_of_splitDot_ne_zero hp.n_pos hp.nonvanish
  have h1 : (1 : ℝ) ≤ |(f i : ℝ)| := by
    have : (1 : ℤ) ≤ |f i| := Int.one_le_abs hi
    exact_mod_cast this
  have h3 : 1 ≤ Real.exp (F * n) := h1.trans (hp.coeff i)
  have h4 : 0 ≤ F * (n : ℝ) := Real.one_le_exp_iff.mp h3
  have hn : (0 : ℝ) < n := by exact_mod_cast hp.n_pos
  nlinarith

lemma H_nonneg (hp : Proximity I n f θ a Y D F H P) : 0 ≤ H := by
  obtain ⟨_, ⟨i, hi⟩⟩ := exists_ne_zero_of_splitDot_ne_zero hp.n_pos hp.nonvanish
  have h1 : (1 : ℝ) ≤ |(Y i : ℝ)| := by
    have : (1 : ℤ) ≤ |Y i| := Int.one_le_abs hi
    exact_mod_cast this
  have h3 : 1 ≤ Real.exp H := h1.trans (hp.target i)
  exact Real.one_le_exp_iff.mp h3

lemma card_pos (hp : Proximity I n f θ a Y D F H P) : 0 < (Fintype.card I : ℝ) := by
  obtain ⟨_, ⟨i, _⟩⟩ := exists_ne_zero_of_splitDot_ne_zero hp.n_pos hp.nonvanish
  have : Nonempty I := ⟨i⟩
  exact_mod_cast Fintype.card_pos

/-- The budget forces `P > 2·(D + F + 4 + H)`. -/
lemma P_gt (hp : Proximity I n f θ a Y D F H P) : 2 * (D + F + 4 + H) < P := by
  have hθP : θ * P ≤ (1 / 2) * P := mul_le_mul_of_nonneg_right hp.rate hp.P_nonneg
  linarith [hp.gain]

/-- **Proximity squeeze.** Under the framework's own budget, the closeness required by
`PairVanishes.far` forces every coordinate of the atom to be within
`e^{−H}·(card I)^{−2}·e^{−2F−8}` of the integral target. -/
theorem squeeze (hp : Proximity I n f θ a Y D F H P) (i : I) :
    ‖(Y i : ℂ) - a i‖ < Real.exp (-H) * (Fintype.card I : ℝ)⁻¹ ^ 2 * Real.exp (-2 * F - 8) := by
  have hclose : ‖(Y i : ℂ) - a i‖ ≤ Real.exp (H - P) := hp.close i
  have h1 : Real.exp (H - P) < Real.exp (-H - 2 * (D + F + 4)) := by
    apply Real.exp_lt_exp.mpr
    linarith [hp.P_gt]
  have hD : Real.exp (-2 * D) ≤ (Fintype.card I : ℝ)⁻¹ ^ 2 := by
    have hinv : (Real.exp D)⁻¹ ≤ (Fintype.card I : ℝ)⁻¹ := inv_anti₀ hp.card_pos hp.card
    have hsq : (Real.exp D)⁻¹ ^ 2 ≤ (Fintype.card I : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos D).le) hinv 2
    have hexp : Real.exp (-2 * D) = (Real.exp D)⁻¹ ^ 2 := by
      rw [show -2 * D = -(2 * D) by ring, Real.exp_neg, inv_pow, ← Real.exp_nat_mul]
      norm_num
    rw [hexp]
    exact hsq
  have h2 : Real.exp (-H - 2 * (D + F + 4)) ≤
      Real.exp (-H) * (Fintype.card I : ℝ)⁻¹ ^ 2 * Real.exp (-2 * F - 8) := by
    have hsplit : Real.exp (-H - 2 * (D + F + 4)) =
        Real.exp (-H) * Real.exp (-2 * D) * Real.exp (-2 * F - 8) := by
      have : -H - 2 * (D + F + 4) = -H + -2 * D + (-2 * F - 8) := by ring
      rw [this, Real.exp_add, Real.exp_add]
    rw [hsplit]
    have hF : 0 ≤ Real.exp (-H) := (Real.exp_pos _).le
    have hG : 0 ≤ Real.exp (-2 * F - 8) := (Real.exp_pos _).le
    have hmul : Real.exp (-H) * Real.exp (-2 * D) ≤ Real.exp (-H) * (Fintype.card I : ℝ)⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left hD hF
    exact mul_le_mul_of_nonneg_right hmul hG
  exact lt_of_le_of_lt hclose (lt_of_lt_of_le h1 h2)

/-- In particular the required closeness is `< 1/2` in every coordinate. -/
theorem lt_half (hp : Proximity I n f θ a Y D F H P) (i : I) :
    ‖(Y i : ℂ) - a i‖ < 1 / 2 := by
  have hs := hp.squeeze i
  have hH : Real.exp (-H) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hp.H_nonneg])
  have hcard : (Fintype.card I : ℝ)⁻¹ ^ 2 ≤ 1 := by
    have hc : (1 : ℝ) ≤ (Fintype.card I : ℝ) := by
      have hnat : 0 < Fintype.card I := Nat.cast_pos.mp hp.card_pos
      exact_mod_cast Nat.succ_le_of_lt hnat
    have hinv : (Fintype.card I : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
    have hnn : (0 : ℝ) ≤ (Fintype.card I : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
    nlinarith
  have hF : Real.exp (-2 * F - 8) ≤ Real.exp (-8) :=
    Real.exp_le_exp.mpr (by linarith [hp.F_nonneg])
  have h8 : Real.exp (-8) < 1 / 2 := by
    have h9 : (9 : ℝ) ≤ Real.exp 8 := by
      have := Real.add_one_le_exp 8; norm_num at this ⊢; linarith
    rw [Real.exp_neg 8, inv_lt_comm₀ (Real.exp_pos 8) (by norm_num)]
    linarith
  have hmul1 : Real.exp (-H) * (Fintype.card I : ℝ)⁻¹ ^ 2 ≤ 1 := by
    have hnn : (0 : ℝ) ≤ (Fintype.card I : ℝ)⁻¹ ^ 2 := by positivity
    nlinarith [Real.exp_pos (-H)]
  have hmul2 : Real.exp (-H) * (Fintype.card I : ℝ)⁻¹ ^ 2 * Real.exp (-2 * F - 8) ≤
      Real.exp (-8) := by
    have hG : 0 ≤ Real.exp (-2 * F - 8) := (Real.exp_pos _).le
    calc Real.exp (-H) * (Fintype.card I : ℝ)⁻¹ ^ 2 * Real.exp (-2 * F - 8)
        ≤ 1 * Real.exp (-2 * F - 8) := mul_le_mul_of_nonneg_right hmul1 hG
      _ = Real.exp (-2 * F - 8) := one_mul _
      _ ≤ Real.exp (-8) := hF
  exact lt_trans hs (lt_of_le_of_lt hmul2 h8)

/-- The atom is bounded by `2` in every coordinate (with a 0/1-valued target). -/
theorem norm_lt_two (hp : Proximity I n f θ a Y D F H P) (hY01 : ∀ i, Y i = 0 ∨ Y i = 1)
    (i : I) : ‖a i‖ < 2 := by
  have h1 := hp.lt_half i
  have h2 : ‖a i‖ ≤ ‖(Y i : ℂ)‖ + ‖a i - (Y i : ℂ)‖ := norm_le_insert' (a i) ((Y i : ℂ))
  have h3 : ‖(Y i : ℂ)‖ ≤ 1 := by
    rcases hY01 i with h | h <;> simp [h]
  have h4 : ‖a i - (Y i : ℂ)‖ < 1 / 2 := by simpa [norm_sub_rev] using h1
  linarith

/-- A rational-integer coordinate of the atom must be exactly the target value, so with a
0/1-valued target it is `0` or `1`. -/
theorem int_coord (hp : Proximity I n f θ a Y D F H P) {i : I} {z : ℤ}
    (ha : a i = (z : ℂ)) (hY01 : Y i = 0 ∨ Y i = 1) :
    (z = 0 ∧ Y i = 0) ∨ (z = 1 ∧ Y i = 1) := by
  have h1 := hp.lt_half i
  rw [ha] at h1
  have h2 : ‖((Y i : ℂ) - (z : ℂ))‖ = |((Y i - z : ℤ) : ℝ)| := by
    rw [← Int.cast_sub, Complex.norm_intCast]
  rw [h2] at h1
  have h3 : |((Y i - z : ℤ) : ℝ)| < 1 := by linarith
  have h4 : |Y i - z| < 1 := by exact_mod_cast h3
  have h5 : Y i - z = 0 := Int.abs_lt_one_iff.mp h4
  have hz : z = Y i := by omega
  rcases hY01 with h | h
  · left; exact ⟨by omega, h⟩
  · right; exact ⟨by omega, h⟩

/-- In `PairVanishes.far` the direction leg is `Y − a`; the closeness therefore forces every
coordinate of the direction leg to have norm `< 1/2`. -/
theorem dirLeg (hp : Proximity I n f θ a Y D F H P) {b : I → ℂ} (hb : ∀ i, (Y i : ℂ) - a i = b i)
    (i : I) : ‖b i‖ < 1 / 2 := by
  simpa [hb i] using hp.lt_half i

/-- No coordinate of the direction leg can have norm `≥ 1`. -/
theorem not_dirLeg_of_norm_ge_one (hp : Proximity I n f θ a Y D F H P) {b : I → ℂ}
    (hb : ∀ i, (Y i : ℂ) - a i = b i) {i : I} (hi : 1 ≤ ‖b i‖) : False := by
  linarith [hp.dirLeg hb i]

end Proximity

/-! ## 3. Wire/triple targets are 0/1-valued -/

/-- `IsTarget.zero_or_one` for an integer-valued target on the identity lift: every wire/triple
target is `0/1`-valued. -/
theorem isTarget_int_valued {X : Type} {L : Layout Plane X} {Y : X → ℤ} {w : ℝ}
    (hY : IsTarget L (fun x => (Y x : ℂ)) w) (x : X) : Y x = 0 ∨ Y x = 1 := by
  rcases hY.zero_or_one x with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

/-- With a general entry lift, every coordinate of the target that the lift reads with a nonzero
sign is `0` or `±1`. -/
theorem isTarget_lift_int_valued {I X : Type} {L : Layout Plane X} {E : EntryLift I X}
    {Y : I → ℤ} {w : ℝ} (hY : IsTarget L (E.act fun i => (Y i : ℂ)) w) {x : X}
    (hx : E.sign x ≠ 0) : Y (E.row x) = 0 ∨ Y (E.row x) = 1 ∨ Y (E.row x) = -1 := by
  have h : (E.sign x : ℂ) * (Y (E.row x) : ℂ) = 0 ∨
      (E.sign x : ℂ) * (Y (E.row x) : ℂ) = 1 := by
    simpa [EntryLift.act] using hY.zero_or_one x
  have hb : |E.sign x| ≤ 1 := E.bound x
  have hs : E.sign x = 1 ∨ E.sign x = -1 := by
    have : -1 ≤ E.sign x ∧ E.sign x ≤ 1 := abs_le.mp hb
    omega
  rcases h with h0 | h1
  · rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (Int.cast_eq_zero.mp h) hx
    · left; exact_mod_cast h
  · rcases hs with hs | hs
    · right; left; rw [hs] at h1
      have h2 : (Y (E.row x) : ℂ) = 1 := by linear_combination h1
      exact_mod_cast h2
    · right; right; rw [hs] at h1
      have h2 : (-1 : ℂ) * (Y (E.row x) : ℂ) = 1 := h1
      have h3 : (Y (E.row x) : ℂ) = -1 := by linear_combination -h2
      exact_mod_cast h3

/-- **The format obligation is satisfiable.** Any target with a coordinate equal to `1` can be
read as a wire target by an entry lift (here the constant lift, at the wire price
`dist s t · bits I`).  So the `IsTarget` half of MA2 §6.2 is not the obstruction: the obstruction is
the closeness. -/
theorem exists_isTarget_lift {I : Type} [Fintype I] [DecidableEq I] (Y : I → ℤ) {s₀ : I}
    (hs : Y s₀ = 1) (s t : Plane) :
    ∃ E : EntryLift I (I × I),
      IsTarget (Layout.wire s t I) (E.act fun i => (Y i : ℂ)) (dist s t * bits I) := by
  let E : EntryLift I (I × I) :=
    { row := fun _ => s₀
      sign := fun p => if p.1 = p.2 then 1 else 0
      bound := fun p => by
        by_cases h : p.1 = p.2 <;> simp [h] }
  refine ⟨E, ?_⟩
  have hT : E.act (fun i => (Y i : ℂ)) = wire I ℂ := by
    funext ⟨x, y⟩
    simp only [EntryLift.act, E, wire]
    by_cases h : x = y <;> simp [h, hs]
  rw [hT]
  have : Nonempty I := ⟨s₀⟩
  exact IsTarget.wire s t I

/-! ## 4. The MA2 §3 character coordinates -/

/-- The principal-character coordinate `A_{χ₀}(r)` of the MA2 §3 atom is a rational integer. -/
theorem Achi_principal_exists_intCast (U N : ℕ) [Fact (1 < N)] (r : ℕ) :
    ∃ z : ℤ, Achi U N (1 : DirichletCharacter ℂ N) r = (z : ℂ) := by
  have h : ∀ p : ℕ × ℕ, ∃ z : ℤ,
      (truncatedMoebius U p.1 : ℂ) * (1 : DirichletCharacter ℂ N) ((p.1 * p.2 : ℕ) : ZMod N) =
        (z : ℂ) := by
    intro p
    obtain ⟨z, hz⟩ := truncatedMoebius_complex_exists_intCast U p.1
    by_cases hu : IsUnit ((p.1 * p.2 : ℕ) : ZMod N)
    · obtain ⟨u, hu'⟩ := hu
      refine ⟨z, ?_⟩
      rw [hz]
      have h1 : (1 : DirichletCharacter ℂ N) ((p.1 * p.2 : ℕ) : ZMod N) = 1 := by
        rw [← hu']; simp
      rw [h1]; simp
    · refine ⟨0, ?_⟩
      rw [MulChar.map_nonunit _ hu]; simp
  choose g hg using h
  refine ⟨∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r), g p, ?_⟩
  unfold Achi
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl fun p _ => hg p

/-- The MA2 §3 direction coordinate `conj B_χ(s) = conj χ(s)` has norm exactly `1` at every
admissible index (`s` in the reflected range and coprime to `N`). -/
theorem norm_star_Bchi_eq_one (N : ℕ) [Fact (1 < N)] (χ : DirichletCharacter ℂ N) {s : ℕ}
    (hs : s ∈ reflectedRange N) (hu : IsUnit (s : ZMod N)) :
    ‖star (Bchi N χ s)‖ = 1 := by
  have hB : Bchi N χ s = χ (s : ZMod N) := ite_eq_left hs
  rw [hB, norm_star]
  obtain ⟨u, hu'⟩ := hu
  have hpow : χ (s : ZMod N) ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← hu', ← map_pow]
    have : ((u : ZMod N) ^ Fintype.card (ZMod N)ˣ : ZMod N) = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    rw [this, map_one]
  have hcard : Fintype.card (ZMod N)ˣ ≠ 0 := Fintype.card_ne_zero
  exact Complex.norm_eq_one_of_pow_eq_one hpow hcard

/-! ## 5. The two character-atom no-gos -/

/-- **Base-leg no-go (kernel-checked half).** If the MA2 §3 base atom is within the proximity of a
wire/triple target (identity lift), then every principal-character coordinate `A_{χ₀}(r)` is `0`
or `1`. -/
theorem charBaseAtom_proximity_principal {I : Type} [Fintype I] {n : ℕ} {f : (Fin n → I) → ℤ}
    {θ : ℝ} {a : I → ℂ} {Y : I → ℤ} {D F H P w : ℝ} {L : Layout Plane I}
    (hp : Proximity I n f θ a Y D F H P)
    (hY : IsTarget L (fun i => (Y i : ℂ)) w)
    {i : I} {U N r : ℕ} [Fact (1 < N)]
    (ha : a i = Achi U N (1 : DirichletCharacter ℂ N) r) :
    Achi U N (1 : DirichletCharacter ℂ N) r = 0 ∨ Achi U N (1 : DirichletCharacter ℂ N) r = 1 := by
  obtain ⟨z, hz⟩ := Achi_principal_exists_intCast U N r
  have h01 : Y i = 0 ∨ Y i = 1 := isTarget_int_valued hY i
  rcases hp.int_coord (ha.trans hz) h01 with ⟨h, _⟩ | ⟨h, _⟩
  · left; rw [hz]; exact_mod_cast h
  · right; rw [hz]; exact_mod_cast h

/-- The same with a general entry lift: at every coordinate the lift reads with a nonzero sign,
the principal-character coordinate must be `0` or `±1`. -/
theorem charBaseAtom_proximity_principal_lift {I X : Type} [Fintype I] {n : ℕ}
    {f : (Fin n → I) → ℤ} {θ : ℝ} {a : I → ℂ} {Y : I → ℤ} {D F H P w : ℝ}
    {L : Layout Plane X} {E : EntryLift I X}
    (hp : Proximity I n f θ a Y D F H P)
    (hY : IsTarget L (E.act fun i => (Y i : ℂ)) w) {x : X} (hx : E.sign x ≠ 0)
    {U N r : ℕ} [Fact (1 < N)]
    (ha : a (E.row x) = Achi U N (1 : DirichletCharacter ℂ N) r) :
    Achi U N (1 : DirichletCharacter ℂ N) r = 0 ∨
      Achi U N (1 : DirichletCharacter ℂ N) r = 1 ∨
      Achi U N (1 : DirichletCharacter ℂ N) r = -1 := by
  obtain ⟨z, hz⟩ := Achi_principal_exists_intCast U N r
  have hYv : Y (E.row x) = 0 ∨ Y (E.row x) = 1 ∨ Y (E.row x) = -1 :=
    isTarget_lift_int_valued hY hx
  have hclose : ‖(Y (E.row x) : ℂ) - a (E.row x)‖ < 1 / 2 := hp.lt_half (E.row x)
  rw [ha, hz] at hclose
  have h2 : ‖((Y (E.row x) : ℂ) - (z : ℂ))‖ = |((Y (E.row x) - z : ℤ) : ℝ)| := by
    rw [← Int.cast_sub, Complex.norm_intCast]
  rw [h2] at hclose
  have h3 : |((Y (E.row x) - z : ℤ) : ℝ)| < 1 := by linarith
  have h4 : |Y (E.row x) - z| < 1 := by exact_mod_cast h3
  have h5 : Y (E.row x) - z = 0 := Int.abs_lt_one_iff.mp h4
  rcases hYv with h | h | h
  · left; rw [hz]; exact_mod_cast (by omega : z = 0)
  · right; left; rw [hz]; exact_mod_cast (by omega : z = 1)
  · right; right; rw [hz]; exact_mod_cast (by omega : z = -1)

/-- **Direction-leg no-go (repaired atom).** The MA2 §3 direction leg `conj B_χ(s)` has a
coordinate of norm `1`, so it cannot be the direction `Y − a` of a `PairVanishes.far` package. -/
theorem charDirAtom_no_proximity {I : Type} [Fintype I] {n : ℕ} {f : (Fin n → I) → ℤ}
    {θ : ℝ} {a : I → ℂ} {Y : I → ℤ} {D F H P : ℝ} {N : ℕ} [Fact (1 < N)]
    (hp : Proximity I n f θ a Y D F H P) {i : I} {χ : DirichletCharacter ℂ N} {s : ℕ}
    (hb : (Y i : ℂ) - a i = star (Bchi N χ s)) (hs : s ∈ reflectedRange N)
    (hu : IsUnit (s : ZMod N)) : False := by
  have h1 : ‖star (Bchi N χ s)‖ < 1 / 2 := by
    have := hp.lt_half i
    rwa [hb] at this
  have h2 : ‖star (Bchi N χ s)‖ = 1 := norm_star_Bchi_eq_one N χ hs hu
  linarith

/-- The same statement packaged with the full hypothesis set of the library's `PairVanishes.far`
(vanishing along `Y − a`, nonvanishing on `Y`, budget, rate, and the closeness it would have to
contradict): with a direction coordinate of norm `1` the package is already inconsistent, so
`PairVanishes.far` has nothing left to say (the vanishing hypothesis is not used). -/
theorem charDirAtom_no_far_package {I : Type} [Fintype I] {n : ℕ} {f : (Fin n → I) → ℤ}
    {θ : ℝ} {a : I → ℂ} {Y : I → ℤ} {D F H P : ℝ} {N : ℕ} [Fact (1 < N)]
    (_hvan : PairVanishes f θ a (fun i => (Y i : ℂ) - a i))
    (hn : 0 < n) (hD : (Fintype.card I : ℝ) ≤ Real.exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ Real.exp (F * n)) (hY : ∀ i, |(Y i : ℝ)| ≤ Real.exp H)
    (hne : splitDot f 0 Y 0 ≠ 0) (hθ : θ ≤ 1 / 2) (hP : 0 ≤ P)
    (hgain : D + F + 4 + H < θ * P)
    (hclose : ∀ i, ‖(Y i : ℂ) - a i‖ ≤ Real.exp (H - P)) {i : I} {χ : DirichletCharacter ℂ N}
    {s : ℕ} (hb : (Y i : ℂ) - a i = star (Bchi N χ s)) (hs : s ∈ reflectedRange N)
    (hu : IsUnit (s : ZMod N)) : False :=
  charDirAtom_no_proximity ⟨hn, hD, hf, hY, hne, hθ, hP, hgain, hclose⟩ hb hs hu

/-- **Direction-leg no-go (literal atom).** The literal direction leg `conj P_{χ₀}` has norm at
least `log(N/2) > 1/2` for even `N ≥ 4` (kernel-checked Bertrand bound `norm_Pchi_one_ge`), so it
cannot be the direction `Y − a` of a `PairVanishes.far` package either. -/
theorem literalDirLeg_no_proximity {I : Type} [Fintype I] {n : ℕ} {f : (Fin n → I) → ℤ}
    {θ : ℝ} {a : I → ℂ} {Y : I → ℤ} {D F H P : ℝ} {N : ℕ}
    (hp : Proximity I n f θ a Y D F H P) {i : I} (hN : 4 ≤ N) (hEven : Even N)
    (hb : (Y i : ℂ) - a i = star (Pchi N (1 : DirichletCharacter ℂ N))) : False := by
  have h1 : ‖star (Pchi N (1 : DirichletCharacter ℂ N))‖ < 1 / 2 := by
    have := hp.lt_half i
    rwa [hb] at this
  have h2 : Real.log (N / 2 : ℝ) ≤ ‖Pchi N (1 : DirichletCharacter ℂ N)‖ :=
    B1B1Port.MA11B.norm_Pchi_one_ge hN hEven
  rw [norm_star] at h1
  have h3 : (1 / 2 : ℝ) ≤ Real.log (N / 2 : ℝ) := by
    have hN2 : (2 : ℝ) ≤ (N / 2 : ℝ) := by
      have : (4 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hlog : Real.log 2 ≤ Real.log (N / 2 : ℝ) := Real.log_le_log (by norm_num) hN2
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h
      linarith
    linarith
  linarith

end

/-! ## 6. Axiom check -/

#print axioms B1B1Port.MA2Target.Proximity.squeeze
#print axioms B1B1Port.MA2Target.Proximity.lt_half
#print axioms B1B1Port.MA2Target.Proximity.int_coord
#print axioms B1B1Port.MA2Target.charBaseAtom_proximity_principal
#print axioms B1B1Port.MA2Target.charBaseAtom_proximity_principal_lift
#print axioms B1B1Port.MA2Target.charDirAtom_no_proximity
#print axioms B1B1Port.MA2Target.charDirAtom_no_far_package
#print axioms B1B1Port.MA2Target.literalDirLeg_no_proximity
#print axioms B1B1Port.MA2Target.exists_isTarget_lift

end B1B1Port.MA2Target
