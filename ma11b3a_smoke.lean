import OAI.NumberTheory.Transcendence.Tensor.Dual.Spec
import OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentSpec
import OAI.NumberTheory.Transcendence.Tensor.Price.Basic
import OAI.NumberTheory.Transcendence.Tensor.Price.Width

/-!
# MA11-B3a — exact instance and smoke tests

This file is the B3a node of the MA11.2.8 split (`ATG.md`, MA11.2.8 §1).  It is written
**against the real library definitions** (`Layout`, `Wires`, `Supply`, `ShortSupply`, `TP`,
`Atom`, `EntryLift`, `LaurentLift`, `IsTarget`, `Multiplicity.lift`), i.e. against
`openai/math/lean` (Lean `v4.34.1`), not against a restatement.  Nothing is imported across the
port's toolchain (`v4.36.0`), so this file is checked with the library's own toolchain:

```text
cd ~/github.com/openai/math/lean
lake env lean <path>/ma11b3a_smoke.lean
```

No `sorry`; every declaration below depends only on `[propext, Classical.choice, Quot.sound]`.

## What B3a asks for

* specify the layout `L`, the entry or Laurent lift `E`, the price `w − g`, the house bound and the
  geometric-grid width — `B3Instance` (§6) mirrors the hypotheses of `Multiplicity.lift`
  (`Dual/Spec.lean:56-71`) verbatim and adds the grid width `W`;
* treat the sign of `w − g` explicitly — §1, §5, §7;
* test the zero and singleton-grid instances against the real `TP` / `ShortSupply` — §2 and §4.

## What is proved

* **§1 Negative-price rigidity.**  Wire networks never cost less than zero, so `Supply L T p` is
  impossible for `p < 0`, a short sum at a negative price has no summands, and
  `eq_zero_of_tp_of_neg`: `TP L T p` with `p < 0` forces `T = 0`.  Hence at a negative price the
  cheap tensors are exactly the zero tensor (`tp_neg_iff`), while at price zero nonzero tensors
  are cheap (`exists_ne_zero_tp_zero`).
* **§2 Zero instance.**  `atom_zero` / `atom_zero_laurent`: the zero atom is integral, satisfies
  every house bound and is cheap at *every* price, after any entry or Laurent lift.  This also
  discharges direction nonemptiness (`B3Instance.cheapDir_nonempty`).
* **§3 The grid.**  `geomGrid_integral`, `geomGrid_house` (`W ≤ B`), `geomGrid_conj`: grid atoms are
  algebraic integers inside the house bound, and every conjugate fixes them.  So the containment
  reduces to one price statement per grid atom (`B3Instance.containment_iff'`).
* **§4 Singleton-grid instance.**  `atom_one_iff`: for a general lift the all-ones atom is cheap
  exactly when the lift's sign pattern is cheap.  `atom_one_iff_idLift`: for the identity lift it
  is cheap exactly at the nonnegative prices.  `atom_one_iff_laurent` is the Laurent version.
* **§5 Refutation at negative price.**  `not_geomGrid_cheap_of_neg` /
  `not_geomGrid_cheap_laurent_of_neg`: if `w − g < 0`, no geometric-grid atom is cheap at price
  `w − g`, so the containment claimed by MA11-B3 is false.
* **§6 The exact instance.**  The source's hypotheses force `0 ≤ w` (`isTarget_nonneg`) and
  `0 ≤ w + h` (`B3Instance.w_add_h_nonneg`), and exclude the degenerate lift `sign = 0`
  (`B3Instance.sign_ne_zero`) — but they do **not** force `0 ≤ w − g`.
* **§7 `toyInstance`.**  A realizable instance of the source's hypotheses with `w − g < 0`; its
  containment is false (`toyInstance_not_containment`).
* **§8 `posInstance`.**  A realizable nondegenerate instance with `w − g = 1/2 > 0` in which the
  singleton-grid smoke test passes (`posInstance_one_mem_cheapBase`).

## Verdict

B3a is resolved, and it does what it was designed to do: it detects a false instance.  The
geometric-grid containment, read with the source's hypotheses as stated, is **false whenever
`w − g < 0`**, and `w − g < 0` is not excluded by the source.  The amended instance — `0 ≤ w − g`
together with a lift whose sign pattern is priced — is well formed and non-vacuous.

No `ShortSupply` witness for a nonconstant grid atom is constructed here (that is B3b), no
containment is proved in the positive regime, and nothing is claimed about `T_II(N)`.
-/

noncomputable section

namespace MA11B3a

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Dual
open Filter

/-! ## 1. Negative prices: only the zero tensor is cheap -/

/-- Wire networks never cost less than zero. -/
theorem wires_cost_nonneg {S : Type} [PseudoMetricSpace S] (W : Wires S) : 0 ≤ W.cost := by
  unfold Wires.cost
  exact Finset.sum_nonneg fun _ _ => mul_nonneg dist_nonneg (bits_nonneg _)

/-- No tensor is supplied at a negative price. -/
theorem not_supply_of_neg {S X : Type} [PseudoMetricSpace S] {L : Layout S X} {T : X → ℂ}
    {p : ℝ} (hp : p < 0) : ¬ Supply L T p := by
  rintro ⟨W, hW, _⟩
  have := (wires_cost_nonneg W).trans hW
  linarith

/-- A short sum at a negative price has no summands, so it is the zero tensor. -/
theorem eq_zero_of_shortSupply_of_neg {S X : Type} [PseudoMetricSpace S] {L : Layout S X}
    {T : X → ℂ} {p r : ℝ} (h : ShortSupply L T p r) (hp : p < 0) : T = 0 := by
  obtain ⟨J, _, U, _, hU, rfl⟩ := h
  have hJ : IsEmpty J := ⟨fun j => not_supply_of_neg hp (hU j)⟩
  have hempty : (Finset.univ : Finset J) = ∅ := Finset.univ_eq_empty
  rw [hempty, Finset.sum_empty]

/-- **Negative-price rigidity.**  A tensor that is cheap at a negative price is the zero tensor. -/
theorem eq_zero_of_tp_of_neg {S X : Type} [PseudoMetricSpace S] {L : Layout S X} {T : X → ℂ}
    {p : ℝ} (h : TP L T p) (hp : p < 0) : T = 0 := by
  have hε : 0 < -p / 2 := by linarith
  obtain ⟨n, hn1, hn2⟩ := ((Filter.eventually_ge_atTop 1).and (h (-p / 2) hε)).exists
  have hn : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hneg : (p + -p / 2) * (n : ℝ) < 0 := mul_neg_of_neg_of_pos (by linarith) hn
  have hz : tpow T n = 0 := eq_zero_of_shortSupply_of_neg hn2 hneg
  funext x
  have hx : T x ^ n = 0 := by
    have := congrFun hz (fun _ => x)
    simpa [tpow_apply, Finset.prod_const] using this
  have hn0 : n ≠ 0 := by omega
  exact (pow_eq_zero_iff hn0).mp hx

/-- At a negative price the cheap tensors are exactly the zero tensor. -/
theorem tp_neg_iff {S X : Type} [PseudoMetricSpace S] {L : Layout S X} {T : X → ℂ} {p : ℝ}
    (hp : p < 0) : TP L T p ↔ T = 0 :=
  ⟨fun h => eq_zero_of_tp_of_neg h hp, fun h => h ▸ TP.zero L p⟩

/-- At price zero, nonzero tensors can be cheap (constants are). -/
theorem tp_const_zero {S X : Type} [PseudoMetricSpace S] (L : Layout S X) [Finite X] (c : ℂ) :
    TP L (fun _ => c) 0 :=
  TP.const L c

/-- So the price-zero cheap locus is not the zero tensor. -/
theorem exists_ne_zero_tp_zero {S X : Type} [PseudoMetricSpace S] (L : Layout S X) [Finite X]
    [Nonempty X] : ∃ T : X → ℂ, T ≠ 0 ∧ TP L T 0 := by
  refine ⟨fun _ => 1, ?_, tp_const_zero L 1⟩
  intro h
  exact one_ne_zero (congrFun h (Classical.arbitrary X))

/-! ## 2. Smoke test: the zero instance -/

/-- **Zero instance (entry lift).**  The zero atom is integral, satisfies every house bound and is
cheap at every price — including negative prices — after any entry lift. -/
theorem atom_zero {I X : Type} {L : Layout Plane X} (E : EntryLift I X) (B p : ℝ) :
    Atom (fun T => TP L (E.act T)) B p (fun _ => 0) where
  integral _ := isIntegral_zero
  house σ _ := by
    rw [map_zero, norm_zero]
    exact le_of_lt (Real.rpow_pos_of_pos (by norm_num) B)
  cheap σ := by
    have h0 : E.act (σ ∘ fun _ : I => (0 : qbar)) = 0 := by
      funext x; simp [EntryLift.act]
    rw [h0]
    exact TP.zero L p

/-- **Zero instance (Laurent lift).**  The same holds for the Laurent price
`∀ t ≠ 0, TP L (E.eval t ·) p`. -/
theorem atom_zero_laurent {I X : Type} {L : Layout Plane X} (E : LaurentLift I X) (B p : ℝ) :
    Atom (E.Price L) B p (fun _ => 0) where
  integral _ := isIntegral_zero
  house σ _ := by
    rw [map_zero, norm_zero]
    exact le_of_lt (Real.rpow_pos_of_pos (by norm_num) B)
  cheap σ t _ := by
    have h0 : E.eval t (σ ∘ fun _ : I => (0 : qbar)) = 0 := by
      funext x; simp [LaurentLift.eval]
    rw [h0]
    exact TP.zero L p

/-- A Laurent price at a negative price forces the entry-lift action to vanish. -/
theorem act_eq_zero_of_laurentPrice_of_neg {I X : Type} {L : Layout Plane X}
    (E : LaurentLift I X) {T : I → ℂ} {p : ℝ} (h : E.Price L T p) (hp : p < 0) :
    E.act T = 0 := by
  have h1 : E.eval 1 T = E.act T := by
    funext x; simp [LaurentLift.eval, EntryLift.act]
  rw [← h1]
  exact eq_zero_of_tp_of_neg (h 1 one_ne_zero) hp

/-! ## 3. The geometric grid and the algebraic half of the instance -/

/-- The geometric grid `{1, 2, 4, …, 2^W}^I` of MA11-B1, as a set of `qbar`-valued atoms. -/
def geomGrid (I : Type) (W : ℕ) : Set (I → qbar) :=
  {a | ∀ i, ∃ k : ℕ, k ≤ W ∧ a i = (2 : qbar) ^ k}

theorem one_mem_geomGrid (I : Type) (W : ℕ) : (fun _ : I => (1 : qbar)) ∈ geomGrid I W :=
  fun _ => ⟨0, Nat.zero_le W, by simp⟩

theorem geomGrid_nonempty (I : Type) (W : ℕ) : (geomGrid I W).Nonempty :=
  ⟨_, one_mem_geomGrid I W⟩

theorem geomGrid_ne_zero {I : Type} {W : ℕ} {a : I → qbar} (ha : a ∈ geomGrid I W) (i : I) :
    a i ≠ 0 := by
  obtain ⟨k, _, hk⟩ := ha i
  rw [hk]
  exact pow_ne_zero k (by norm_num)

/-- Grid atoms are algebraic integers. -/
theorem geomGrid_integral {I : Type} {W : ℕ} {a : I → qbar} (ha : a ∈ geomGrid I W) (i : I) :
    IsIntegral ℤ (a i) := by
  obtain ⟨k, _, hk⟩ := ha i
  rw [hk]
  have h2 : (2 : qbar) = algebraMap ℤ qbar 2 := by simp
  rw [h2]
  exact (isIntegral_algebraMap (x := (2 : ℤ))).pow k

/-- Grid atoms of width `W` satisfy the source house bound `2^B` as soon as `W ≤ B`. -/
theorem geomGrid_house {I : Type} {W : ℕ} {B : ℝ} {a : I → qbar} (ha : a ∈ geomGrid I W)
    (hWB : (W : ℝ) ≤ B) (σ : qbar →+* ℂ) (i : I) : ‖σ (a i)‖ ≤ (2 : ℝ) ^ B := by
  obtain ⟨k, hkW, hk⟩ := ha i
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hk, map_pow, map_ofNat, norm_pow, h2]
  have hkB : (k : ℝ) ≤ B := by
    have : (k : ℝ) ≤ (W : ℝ) := by exact_mod_cast hkW
    exact this.trans hWB
  calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
    _ ≤ (2 : ℝ) ^ B := Real.rpow_le_rpow_of_exponent_le (by norm_num) hkB

/-- Every conjugate fixes a grid atom: its coordinates are integers. -/
theorem geomGrid_conj {I : Type} {W : ℕ} {a : I → qbar} (ha : a ∈ geomGrid I W)
    (σ : qbar →+* ℂ) : σ ∘ a = fun i => (a i : ℂ) := by
  funext i
  obtain ⟨k, _, hk⟩ := ha i
  have hcast : (((2 : qbar) ^ k : qbar) : ℂ) = (2 : ℂ) ^ k := by norm_cast
  simp only [Function.comp_apply]
  rw [hk, map_pow, map_ofNat, hcast]

/-- So the containment reduces to the price of the lifted atom alone. -/
theorem atom_of_geomGrid_of_cheap {I X : Type} {L : Layout Plane X} {E : EntryLift I X}
    {B p : ℝ} {W : ℕ} {a : I → qbar} (ha : a ∈ geomGrid I W) (hWB : (W : ℝ) ≤ B)
    (hcheap : ∀ σ : qbar →+* ℂ, TP L (E.act (σ ∘ a)) p) :
    Atom (fun T => TP L (E.act T)) B p a where
  integral := geomGrid_integral ha
  house := geomGrid_house ha hWB
  cheap := hcheap

/-- The same, with a single price statement per atom (conjugates do not matter on the grid). -/
theorem atom_of_geomGrid_of_cheap' {I X : Type} {L : Layout Plane X} {E : EntryLift I X}
    {B p : ℝ} {W : ℕ} {a : I → qbar} (ha : a ∈ geomGrid I W) (hWB : (W : ℝ) ≤ B)
    (hcheap : TP L (E.act (fun i => (a i : ℂ))) p) :
    Atom (fun T => TP L (E.act T)) B p a :=
  atom_of_geomGrid_of_cheap ha hWB fun σ => by
    rw [geomGrid_conj ha σ]
    exact hcheap

/-! ## 4. Smoke test: the singleton-grid instance -/

/-- The identity entry lift used by `Multiplicity.exists_sep`. -/
def idLift (I : Type) : EntryLift I I := ⟨id, fun _ => 1, by simp⟩

theorem idLift_act (I : Type) (T : I → ℂ) : (idLift I).act T = T := by
  funext x; simp [idLift, EntryLift.act]

private theorem one_le_two_rpow {B : ℝ} (h1 : (1 : ℝ) ≤ (2 : ℝ) ^ B) : 0 ≤ B := by
  by_contra hB
  have : (2 : ℝ) ^ B < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (lt_of_not_ge hB)
  linarith

/-- **Singleton grid, general lift.**  The all-ones atom is cheap at price `p` exactly when the
sign pattern of the lift is cheap at price `p` (and the house bound holds). -/
theorem atom_one_iff {I X : Type} [Nonempty I] {L : Layout Plane X} (E : EntryLift I X)
    (B p : ℝ) :
    Atom (fun T => TP L (E.act T)) B p (fun _ => 1) ↔
      0 ≤ B ∧ TP L (fun x => (E.sign x : ℂ)) p := by
  constructor
  · intro h
    refine ⟨one_le_two_rpow ?_, ?_⟩
    · simpa [map_one, norm_one] using h.house qbar.val.toRingHom (Classical.arbitrary I)
    · have hc := h.cheap qbar.val.toRingHom
      have he : E.act (qbar.val.toRingHom ∘ fun _ : I => (1 : qbar)) =
          fun x => (E.sign x : ℂ) := by
        funext x; simp [EntryLift.act]
      rwa [he] at hc
  · rintro ⟨hB, hp⟩
    refine ⟨fun _ => isIntegral_one, fun σ _ => ?_, fun σ => ?_⟩
    · rw [map_one, norm_one]
      exact Real.one_le_rpow (by norm_num) hB
    · have he : E.act (σ ∘ fun _ : I => (1 : qbar)) = fun x => (E.sign x : ℂ) := by
        funext x; simp [EntryLift.act]
      rw [he]
      exact hp

/-- **Singleton grid, identity lift.**  With the identity lift the all-ones atom is cheap exactly
at the nonnegative prices (and satisfies the house bound exactly when `0 ≤ B`). -/
theorem atom_one_iff_idLift {I : Type} [Nonempty I] [Finite I] {L : Layout Plane I} (B p : ℝ) :
    Atom (fun T => TP L ((idLift I).act T)) B p (fun _ => 1) ↔ 0 ≤ B ∧ 0 ≤ p := by
  rw [atom_one_iff]
  have hsign : (fun x : I => ((idLift I).sign x : ℂ)) = fun _ => 1 := by
    funext x; simp [idLift]
  rw [hsign]
  refine ⟨fun ⟨hB, h⟩ => ⟨hB, ?_⟩, fun ⟨hB, hp⟩ => ⟨hB, ?_⟩⟩
  · by_contra hp
    have h0 : (fun _ : I => (1 : ℂ)) = 0 := eq_zero_of_tp_of_neg h (lt_of_not_ge hp)
    exact one_ne_zero (congrFun h0 (Classical.arbitrary I))
  · exact (TP.const L 1).mono hp

/-- **Singleton grid, Laurent lift.**  In the Laurent setting the all-ones atom is cheap exactly
when the monomial sign pattern `t ^ degree · * sign ·` is cheap at every nonzero `t`. -/
theorem atom_one_iff_laurent {I X : Type} [Nonempty I] {L : Layout Plane X}
    (E : LaurentLift I X) (B p : ℝ) :
    Atom (E.Price L) B p (fun _ => 1) ↔
      0 ≤ B ∧ ∀ t : ℂ, t ≠ 0 → TP L (fun x => t ^ E.degree x * (E.sign x : ℂ)) p := by
  constructor
  · intro h
    refine ⟨one_le_two_rpow ?_, ?_⟩
    · simpa [map_one, norm_one] using h.house qbar.val.toRingHom (Classical.arbitrary I)
    · intro t ht
      have hc := h.cheap qbar.val.toRingHom t ht
      have he : E.eval t (qbar.val.toRingHom ∘ fun _ : I => (1 : qbar)) =
          fun x => t ^ E.degree x * (E.sign x : ℂ) := by
        funext x; simp [LaurentLift.eval]
      rwa [he] at hc
  · rintro ⟨hB, hp⟩
    refine ⟨fun _ => isIntegral_one, fun σ _ => ?_, fun σ t ht => ?_⟩
    · rw [map_one, norm_one]
      exact Real.one_le_rpow (by norm_num) hB
    · have he : E.eval t (σ ∘ fun _ : I => (1 : qbar)) =
          fun x => t ^ E.degree x * (E.sign x : ℂ) := by
        funext x; simp [LaurentLift.eval]
      rw [he]
      exact hp t ht

/-! ## 5. Negative prices refute the proposed cheap-locus containment -/

/-- At a negative price, a cheap atom is annihilated by the lift, in every conjugate. -/
theorem act_eq_zero_of_atom_of_neg {I X : Type} {L : Layout Plane X} {E : EntryLift I X}
    {B p : ℝ} {a : I → qbar} (h : Atom (fun T => TP L (E.act T)) B p a) (hp : p < 0) :
    ∀ (σ : qbar →+* ℂ) (x : X), E.sign x * σ (a (E.row x)) = 0 := by
  intro σ x
  have hz : E.act (σ ∘ a) = 0 := eq_zero_of_tp_of_neg (h.cheap σ) hp
  exact congrFun hz x

/-- The source's target hypothesis excludes the degenerate lift `sign = 0`. -/
theorem sign_ne_zero_of_isTarget {I X : Type} {L : Layout Plane X} {E : EntryLift I X}
    {Y : I → ℤ} {w : ℝ} (hY : IsTarget L (E.act fun i => (Y i : ℂ)) w) :
    ∃ x, E.sign x ≠ 0 := by
  by_contra h
  apply hY.ne_zero
  funext x
  have hx : E.sign x = 0 := by
    by_contra hx
    exact h ⟨x, hx⟩
  simp [EntryLift.act, hx]

/-- At a negative price no atom with a nonzero coordinate is cheap. -/
theorem not_atom_of_neg {I X : Type} {L : Layout Plane X} {E : EntryLift I X} {B p : ℝ}
    {a : I → qbar} (hs : ∃ x, E.sign x ≠ 0) (ha : ∀ i, a i ≠ 0) (hp : p < 0) :
    ¬ Atom (fun T => TP L (E.act T)) B p a := by
  intro h
  obtain ⟨x, hx⟩ := hs
  have hz := act_eq_zero_of_atom_of_neg h hp qbar.val.toRingHom x
  have hne : (a (E.row x) : ℂ) ≠ 0 := qbar.val.injective.ne (ha (E.row x))
  rcases mul_eq_zero.mp hz with h0 | h0
  · exact hx (Int.cast_eq_zero.mp h0)
  · exact hne h0

/-- The same, using the source's own target hypothesis to exclude the degenerate lift. -/
theorem not_atom_of_neg_of_isTarget {I X : Type} {L : Layout Plane X} {E : EntryLift I X}
    {Y : I → ℤ} {w B p : ℝ} (hY : IsTarget L (E.act fun i => (Y i : ℂ)) w)
    {a : I → qbar} (ha : ∀ i, a i ≠ 0) (hp : p < 0) :
    ¬ Atom (fun T => TP L (E.act T)) B p a :=
  not_atom_of_neg (sign_ne_zero_of_isTarget hY) ha hp

/-- **Negative-price refutation of the grid containment.**  If `w − g < 0`, no geometric-grid atom
is cheap at price `w − g`; in particular the containment of MA11-B3 is false. -/
theorem not_geomGrid_cheap_of_neg {I X : Type} {L : Layout Plane X} {E : EntryLift I X}
    {Y : I → ℤ} {w g B : ℝ} (hY : IsTarget L (E.act fun i => (Y i : ℂ)) w) (hp : w - g < 0)
    (W : ℕ) : ¬ ∀ a ∈ geomGrid I W, Atom (fun T => TP L (E.act T)) B (w - g) a := by
  intro h
  exact not_atom_of_neg_of_isTarget hY
    (fun i => geomGrid_ne_zero (one_mem_geomGrid I W) i)
    hp (h _ (one_mem_geomGrid I W))

/-! ### The Laurent-lift versions -/

/-- At a negative Laurent price, a cheap atom is annihilated by the lift, in every conjugate. -/
theorem act_eq_zero_of_laurentAtom_of_neg {I X : Type} {L : Layout Plane X}
    (E : LaurentLift I X) {B p : ℝ} {a : I → qbar} (h : Atom (E.Price L) B p a) (hp : p < 0)
    (σ : qbar →+* ℂ) : E.act (σ ∘ a) = 0 :=
  act_eq_zero_of_laurentPrice_of_neg E (h.cheap σ) hp

/-- The source's Laurent target hypothesis excludes the degenerate lift `sign = 0`. -/
theorem sign_ne_zero_of_laurent_isTarget {I X : Type} {L : Layout Plane X}
    (E : LaurentLift I X) {Y : I → ℤ} {w : ℝ}
    (hY : IsTarget L (E.leading fun i => (Y i : ℂ)) w) : ∃ x, E.sign x ≠ 0 := by
  by_contra h
  apply hY.ne_zero
  funext x
  have hx : E.sign x = 0 := by
    by_contra hx
    exact h ⟨x, hx⟩
  simp [LaurentLift.leading, hx]

/-- At a negative Laurent price no atom with a nonzero coordinate is cheap. -/
theorem not_laurentAtom_of_neg_of_isTarget {I X : Type} {L : Layout Plane X}
    (E : LaurentLift I X) {Y : I → ℤ} {w B p : ℝ}
    (hY : IsTarget L (E.leading fun i => (Y i : ℂ)) w) {a : I → qbar} (ha : ∀ i, a i ≠ 0)
    (hp : p < 0) : ¬ Atom (E.Price L) B p a := by
  intro h
  obtain ⟨x, hx⟩ := sign_ne_zero_of_laurent_isTarget E hY
  have hz := congrFun (act_eq_zero_of_laurentAtom_of_neg E h hp qbar.val.toRingHom) x
  have hne : (a (E.row x) : ℂ) ≠ 0 := qbar.val.injective.ne (ha (E.row x))
  rcases mul_eq_zero.mp hz with h0 | h0
  · exact hx (Int.cast_eq_zero.mp h0)
  · exact hne h0

/-- **Negative-price refutation, Laurent lift.**  If `w − g < 0`, no geometric-grid atom has a
Laurent price `≤ w − g`. -/
theorem not_geomGrid_cheap_laurent_of_neg {I X : Type} {L : Layout Plane X}
    (E : LaurentLift I X) {Y : I → ℤ} {w g B : ℝ}
    (hY : IsTarget L (E.leading fun i => (Y i : ℂ)) w) (hp : w - g < 0) (W : ℕ) :
    ¬ ∀ a ∈ geomGrid I W, Atom (E.Price L) B (w - g) a := by
  intro h
  exact not_laurentAtom_of_neg_of_isTarget E hY
    (fun i => geomGrid_ne_zero (one_mem_geomGrid I W) i)
    hp (h _ (one_mem_geomGrid I W))

/-! ## 6. The exact instance -/

/-- The hypotheses of `Multiplicity.lift` (`Dual/Spec.lean:56-71`), bundled with the width `W` of
the proposed geometric grid.  This is the exact instance to which MA11-B3 refers. -/
structure B3Instance (I X : Type) where
  L : Layout Plane X
  E : EntryLift I X
  Y : I → ℤ
  (w g d h B θ : ℝ)
  W : ℕ
  finiteI : Finite I
  hY : IsTarget L (E.act fun i => (Y i : ℂ)) w
  hwidth : Width L.supp 100
  hB : 100 ≤ B
  hI : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ B
  hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B
  hg : 0 < g
  hgd : g ≤ d
  hd : 1 ≤ d
  hdh : d ≤ h
  hexpensive : ∀ T : I → ℂ, TP L (E.act T) (w + h)
  hθ : 0 ≤ θ
  hθ' : θ ≤ 1 / 2
  hrate : 2 * d * θ + 400 * Real.sqrt θ ≤ g / 2

/-- A target price is never negative. -/
theorem isTarget_nonneg {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
    (h : IsTarget L Y w) : 0 ≤ w := by
  induction h with
  | wire _ _ A => exact mul_nonneg dist_nonneg (bits_nonneg A)
  | triple _ _ _ A => exact mul_nonneg (by unfold perim3; positivity) (bits_nonneg A)
  | prod _ _ i1 i2 => exact add_nonneg i1 i2
  | pi _ ih => exact Finset.sum_nonneg fun i _ => ih i
  | reindex _ _ _ _ ih => exact ih

namespace B3Instance

variable {I X : Type} (S : B3Instance I X)

/-- The actual cheap base locus of the assembler: atoms of house `≤ 2^B` whose lifted conjugates
are `TP`-cheap at price `w − g`. -/
def cheapBase : Set (I → qbar) :=
  {a | Atom (fun T => TP S.L (S.E.act T)) S.B (S.w - S.g) a}

/-- The actual cheap direction locus, at price `w + d`. -/
def cheapDir : Set (I → qbar) :=
  {b | Atom (fun T => TP S.L (S.E.act T)) S.B (S.w + S.d) b}

/-- The cheap-locus containment claimed by MA11-B3. -/
def containment : Prop :=
  ∀ a ∈ geomGrid I S.W, a ∈ S.cheapBase

/-- The zero atom is in the cheap base locus at every price. -/
theorem zero_mem_cheapBase : (fun _ => 0) ∈ S.cheapBase :=
  atom_zero S.E S.B (S.w - S.g)

/-- Direction nonemptiness (MA11.2.1 §2) is routine: the zero atom is cheap at every price. -/
theorem cheapDir_nonempty : S.cheapDir.Nonempty :=
  ⟨_, atom_zero S.E S.B (S.w + S.d)⟩

/-- The target price is nonnegative. -/
theorem w_nonneg : 0 ≤ S.w := isTarget_nonneg S.hY

/-- The lift is not degenerate. -/
theorem sign_ne_zero : ∃ x, S.E.sign x ≠ 0 := sign_ne_zero_of_isTarget S.hY

/-- The expensive price `w + h` is nonnegative (every tensor, in particular the target, is cheap
at that price). -/
theorem w_add_h_nonneg : 0 ≤ S.w + S.h := by
  by_contra h
  have hz : S.E.act (fun i => (S.Y i : ℂ)) = 0 :=
    eq_zero_of_tp_of_neg (S.hexpensive (fun i => (S.Y i : ℂ))) (lt_of_not_ge h)
  exact S.hY.ne_zero hz

/-- The containment is equivalent to the price statement for the lifted grid atoms. -/
theorem containment_iff (hWB : (S.W : ℝ) ≤ S.B) :
    S.containment ↔
      ∀ a ∈ geomGrid I S.W, ∀ σ : qbar →+* ℂ, TP S.L (S.E.act (σ ∘ a)) (S.w - S.g) := by
  constructor
  · intro h a ha σ
    exact (h a ha).cheap σ
  · intro h a ha
    exact atom_of_geomGrid_of_cheap ha hWB (h a ha)

/-- The same, with one price statement per grid atom: the conjugates of a grid atom coincide. -/
theorem containment_iff' (hWB : (S.W : ℝ) ≤ S.B) :
    S.containment ↔
      ∀ a ∈ geomGrid I S.W, TP S.L (S.E.act (fun i => (a i : ℂ))) (S.w - S.g) := by
  rw [S.containment_iff hWB]
  refine ⟨fun h a ha => ?_, fun h a ha σ => ?_⟩
  · have hσ := h a ha qbar.val.toRingHom
    rwa [geomGrid_conj ha qbar.val.toRingHom] at hσ
  · rw [geomGrid_conj ha σ]
    exact h a ha

/-- **If `w − g < 0` the containment is false.** -/
theorem not_containment_of_neg (hp : S.w - S.g < 0) : ¬ S.containment :=
  not_geomGrid_cheap_of_neg S.hY hp S.W

end B3Instance

/-! ## 7. The negative-price regime is not excluded by the source -/

/-- A realizable instance of the source's hypotheses with `w − g < 0` (trivial format `Unit`, the
subsingle layout, the identity lift, `w = 0`, `g = 1`).  Its containment is false by
`B3Instance.not_containment_of_neg`. -/
def toyInstance : B3Instance Unit Unit where
  L := Layout.subsingle Plane Unit
  E := idLift Unit
  Y := fun _ => 1
  w := 0
  g := 1
  d := 1
  h := 1
  B := 100
  θ := 0
  W := 1
  finiteI := inferInstance
  hY := by
    have h0 : IsTarget (Layout.wire (0 : Plane) (0 : Plane) Unit) (wire Unit ℂ)
        (dist (0 : Plane) (0 : Plane) * bits Unit) := IsTarget.wire _ _ Unit
    rw [bits_subsingleton, mul_zero] at h0
    have h1 : IsTarget (Layout.subsingle Plane Unit) (fun _ : Unit => (1 : ℂ)) 0 := by
      let e : Unit ≃ Unit × Unit :=
        ⟨fun _ => ((), ()), fun _ => (), by intro ⟨⟩; rfl, by intro ⟨⟨⟩, ⟨⟩⟩; rfl⟩
      refine IsTarget.reindex h0 e ?_ ?_
      · intro s x y
        simp [Layout.wire]
      · intro z
        simp [wire]
    have hact : (idLift Unit).act (fun _ : Unit => ((1 : ℤ) : ℂ)) = fun _ : Unit => (1 : ℂ) := by
      funext x; simp [idLift, EntryLift.act]
    rwa [hact]
  hwidth := by
    have hsupp : (Layout.subsingle Plane Unit).supp = ∅ := by
      ext s
      simp [Layout.supp, Layout.subsingle]
    rw [hsupp]
    exact width_empty.mono (by norm_num)
  hB := by norm_num
  hI := by
    simp [Nat.card_eq_fintype_card]
    norm_num
  hX := by
    simp [Nat.card_eq_fintype_card]
    norm_num
  hg := by norm_num
  hgd := by norm_num
  hd := by norm_num
  hdh := by norm_num
  hexpensive T := by
    have hconst : (idLift Unit).act T = fun _ : Unit => T () := by
      funext x; simp [idLift, EntryLift.act]
    rw [hconst]
    exact (TP.const _ (T ())).mono (by norm_num)
  hθ := by norm_num
  hθ' := by norm_num
  hrate := by norm_num

theorem toyInstance_neg : toyInstance.w - toyInstance.g < 0 := by
  simp [toyInstance]

/-- The source's hypotheses do not exclude `w − g < 0`, and in that regime the proposed
cheap-locus containment is false. -/
theorem toyInstance_not_containment : ¬ toyInstance.containment :=
  toyInstance.not_containment_of_neg toyInstance_neg

/-! ## 8. The amended instance is not vacuous -/

/-- The wire layout between two sites at distance one, on the alphabet `Bool`. -/
def posLayout : Layout Plane (Bool × Bool) :=
  Layout.wire (0 : Plane) (EuclideanSpace.single 0 (1 : ℝ)) Bool

theorem posLayout_dist : dist (0 : Plane) (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
  rw [dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]

/-- The support of `posLayout` is the two endpoints, so its width is the wire length `1`. -/
theorem posLayout_width : Width posLayout.supp 1 := by
  have hsub : posLayout.supp ⊆ {0, EuclideanSpace.single 0 (1 : ℝ)} := by
    refine (Layout.supp_prod (Layout.atom (0 : Plane) Bool)
      (Layout.atom (EuclideanSpace.single 0 (1 : ℝ)) Bool)).trans ?_
    refine Set.union_subset ?_ ?_
    · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp))
    · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp))
  have hw : Width posLayout.supp
      (dist (0 : Plane) (EuclideanSpace.single 0 (1 : ℝ))) := (width_pair _ _).subset hsub
  rwa [posLayout_dist] at hw

/-- A nondegenerate instance of the source's hypotheses with `w − g = 1/2 > 0`: one wire of price
`1`, the identity lift, `g = 1/2`. -/
noncomputable def posInstance : B3Instance (Bool × Bool) (Bool × Bool) where
  L := posLayout
  E := idLift (Bool × Bool)
  Y := fun i => if i.1 = i.2 then 1 else 0
  w := 1
  g := 1 / 2
  d := 1
  h := 2
  B := 100
  θ := 0
  W := 1
  finiteI := inferInstance
  hY := by
    have h0 : IsTarget posLayout (wire Bool ℂ)
        (dist (0 : Plane) (EuclideanSpace.single 0 (1 : ℝ)) * bits Bool) := IsTarget.wire _ _ Bool
    rw [posLayout_dist, bits_bool, mul_one] at h0
    have hact : (idLift (Bool × Bool)).act
        (fun i : Bool × Bool =>
          (Int.cast (if i.1 = i.2 then (1 : ℤ) else 0) : ℂ)) = wire Bool ℂ := by
      funext i
      by_cases h : i.1 = i.2 <;> simp [idLift, EntryLift.act, wire, h]
    rwa [hact]
  hwidth := posLayout_width.mono (by norm_num)
  hB := by norm_num
  hI := by
    simp [Nat.card_eq_fintype_card]
    norm_num
  hX := by
    simp [Nat.card_eq_fintype_card]
    norm_num
  hg := by norm_num
  hgd := by norm_num
  hd := by norm_num
  hdh := by norm_num
  hexpensive T := by
    rw [idLift_act]
    have hb : bits (Bool × Bool) = 2 := by
      rw [bits_prod, bits_bool]
      norm_num
    refine (tp_format posLayout_width T).mono ?_
    rw [hb]
    norm_num
  hθ := by norm_num
  hθ' := by norm_num
  hrate := by norm_num

theorem posInstance_pos : 0 < posInstance.w - posInstance.g := by
  norm_num [posInstance]

/-- **The singleton-grid smoke test passes** in the positive instance: the all-ones atom lies in
the cheap base locus. -/
theorem posInstance_one_mem_cheapBase :
    (fun _ : Bool × Bool => (1 : qbar)) ∈ posInstance.cheapBase := by
  change Atom (fun T => TP posInstance.L ((idLift (Bool × Bool)).act T)) posInstance.B
    (posInstance.w - posInstance.g) (fun _ => 1)
  rw [atom_one_iff_idLift]
  exact ⟨by norm_num [posInstance], by norm_num [posInstance]⟩

/-- In this instance the containment of MA11-B3 is exactly the statement that every
`{1, 2}`-valued function on `Bool × Bool` is cheap at price `1/2` on the wire layout.  This is
the B3b target, not a B3a statement. -/
theorem posInstance_containment_iff :
    posInstance.containment ↔
      ∀ a ∈ geomGrid (Bool × Bool) posInstance.W,
        TP posInstance.L ((idLift (Bool × Bool)).act (fun i => (a i : ℂ)))
          (posInstance.w - posInstance.g) :=
  posInstance.containment_iff' (by norm_num [posInstance])

end MA11B3a

