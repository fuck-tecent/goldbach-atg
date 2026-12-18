import OAI.NumberTheory.Transcendence.Tensor.Dual.Spec
import OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentSpec
import OAI.NumberTheory.Transcendence.Tensor.Price.Basic
import OAI.NumberTheory.Transcendence.Tensor.Price.Width
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# MA11-B3b — finite-`n` geometric-grid wire construction: refutation on the wire layout

This file resolves the B3b node of the MA11.2.8 split **negatively** for the amended instance of
MA11.2.9 §5: on the wire layout `posLayout` (two sites at distance `1`, alphabet `Bool`) the
geometric-grid atom `a(i) = 2^{i.1 ∧ i.2}` is **not** cheap at price `w − g = 1/2`, so the
containment `geomGrid ⊆ cheapBase` of `posInstance` is false.  It is written against the **real**
library definitions (`Layout`, `Wires`, `Supply`, `ShortSupply`, `TP`, `Atom`, `EntryLift`,
`IsTarget`), i.e. against `openai/math/lean` (Lean `v4.34.1`), and is checked with the library's own
toolchain:

```text
cd ~/github.com/openai/math/lean
lake env lean <path>/ma11b3b_rank_cut.lean
```

No `sorry`; the final declarations depend only on `[propext, Classical.choice, Quot.sound]`.

## What B3b asks for

For one geometric-grid atom at the canonical complex embedding and with the identity lift, an
explicit finite-`n` construction — a wire network with its cost bound, the equality certified by
`W.layout.Res`, and a short-sum decomposition with its cardinality bound — for a bound of the shape

```text
ShortSupply (L.pow n) (tpow a n) (p·n + error(n)) (r·n + error'(n))
```

with errors small enough for the `TP` limit.  The first nonconstant test case is `a = (1,2)` on a
two-letter format, which is exactly `posInstance` of MA11-B3a (`ma11b3a_smoke.lean`): its
containment is the statement that every `{1,2}`-valued function on `Bool × Bool` is cheap at price
`1/2` on the wire layout.

## What is proved

* **§2 The grid atom has full `s`–`t` rank.**  The `n`-th tensor power of `gridT` is the matrix
  `[[1,1],[1,2]]^{⊗n}`, which is invertible, so its `s`–`t` rank is `2^n`.
* **§3 The cut bound.**  A tensor supplied by a wire network on `L.pow n` factors through the labels
  of the wires crossing any cut that separates the two sites; the number of those labels is `2` to
  the total bit size of the crossing wires.  (Auxiliary sites are allowed; the argument is a
  factorization through the crossing labels, with the labels internal to each side summed out.)
* **§4 A cheap cut exists.**  Among the `N` spheres of radius `k/N` around the first site, one is
  crossed by wires of total bit size at most `cost + (total bit size)/N`: a wire of length `ℓ`
  crosses at most `Nℓ + 1` of the spheres.  Hence a tensor supplied at price `P` factors through an
  index set of size at most `2^(P+δ)` for every `δ > 0`.
* **§5 The refutation.**  `not_tp_gridT`: `¬ TP posLayout gridT (1/2)`.  A short sum of `2^{εn}`
  summands at price `(1/2+ε)n` has `s`–`t` rank at most `2^{(1/2+3ε)n} < 2^n`.  Consequently
  `not_B3bTarget` and `posInstance_not_containment`.

## Verdict

B3b is resolved negatively for the wire-layout instance: the non-local geometric-grid atoms cost
the full wire price, not `w − g`.  This refutes the proposed containment instance (the "layout
specific counterexample" of MA11.2.8 §2); it does not touch the grid theorem MA11-B1, which is
conditional on the containment, and it claims nothing about `T_II(N)`.
-/

noncomputable section

namespace MA11B3b

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Dual
open Filter
open Classical

/-! ## 0. The instance -/

/-- The wire layout between two sites at distance one, on the alphabet `Bool`. -/
def posLayout : Layout Plane (Bool × Bool) :=
  Layout.wire (0 : Plane) (EuclideanSpace.single 0 (1 : ℝ)) Bool

theorem posLayout_dist : dist (0 : Plane) (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
  rw [dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]

/-- The geometric grid `{1, 2, 4, …, 2^W}^I` of MA11-B1. -/
def geomGrid (I : Type) (W : ℕ) : Set (I → qbar) :=
  {a | ∀ i, ∃ k : ℕ, k ≤ W ∧ a i = (2 : qbar) ^ k}

/-- The identity entry lift. -/
def idLift (I : Type) : EntryLift I I := ⟨id, fun _ => 1, by simp⟩

theorem idLift_act (I : Type) (T : I → ℂ) : (idLift I).act T = T := by
  funext x; simp [idLift, EntryLift.act]

/-- The smallest non-local grid atom: `a(i) = 2^{i.1 ∧ i.2}`. -/
def gridAtom : Bool × Bool → qbar := fun i => if i.1 && i.2 then 2 else 1

theorem gridAtom_mem : gridAtom ∈ geomGrid (Bool × Bool) 1 := by
  rintro ⟨a, b⟩
  cases a <;> cases b
  · exact ⟨0, by decide, by simp [gridAtom]⟩
  · exact ⟨0, by decide, by simp [gridAtom]⟩
  · exact ⟨0, by decide, by simp [gridAtom]⟩
  · exact ⟨1, by decide, by simp [gridAtom]⟩

/-- Its complex image. -/
def gridT : Bool × Bool → ℂ := fun i => if i.1 && i.2 then 2 else 1

theorem gridT_eq_cast : gridT = fun i => (gridAtom i : ℂ) := by
  funext i
  by_cases h : i.1 && i.2
  · simp [gridT, gridAtom, h]; norm_cast
  · simp [gridT, gridAtom, h]

/-! ## 1. The s–t matrix of a tensor -/

/-- The matrix of a tensor on the `n`-th power of the wire layout: rows are the `s`-coordinates,
columns the `t`-coordinates. -/
def matOf (n : ℕ) (U : (Fin n → Bool × Bool) → ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b => U (fun j => (a j, b j))

theorem matOf_sum {n : ℕ} {I : Type} (s : Finset I) (U : I → (Fin n → Bool × Bool) → ℂ) :
    matOf n (∑ i ∈ s, U i) = ∑ i ∈ s, matOf n (U i) := by
  ext a b
  simp [matOf, Finset.sum_apply, Matrix.sum_apply]

/-! ## 2. The grid atom has full rank at every tensor power -/

/-- The inverse of the `2 × 2` matrix of `gridT`. -/
def gridTinv : Bool × Bool → ℂ
  | (false, false) => 2
  | (false, true) => -1
  | (true, false) => -1
  | (true, true) => 1

theorem gridT_mul_inv (x y : Bool) :
    ∑ c : Bool, gridT (x, c) * gridTinv (c, y) = if x = y then 1 else 0 := by
  cases x <;> cases y <;> simp [gridT, gridTinv] <;> norm_num

theorem matOf_tpow_mul_inv (n : ℕ) :
    matOf n (tpow gridT n) * matOf n (tpow gridTinv n) = 1 := by
  ext a b
  simp only [Matrix.mul_apply, matOf, Matrix.of_apply, tpow_apply, Matrix.one_apply]
  have h : ∀ c : Fin n → Bool, (∏ j, gridT (a j, c j)) * (∏ j, gridTinv (c j, b j)) =
      ∏ j, (gridT (a j, c j) * gridTinv (c j, b j)) := fun _ => Finset.prod_mul_distrib.symm
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (j : Fin n) (c : Bool) => gridT (a j, c) * gridTinv (c, b j))]
  simp_rw [gridT_mul_inv]
  rw [Finset.prod_boole]
  simp [funext_iff]

theorem card_le_rank_tpow (n : ℕ) :
    Fintype.card (Fin n → Bool) ≤ (matOf n (tpow gridT n)).rank := by
  rw [MatrixApprox.le_rank_iff_op]
  refine ⟨1, matOf n (tpow gridTinv n), ?_⟩
  rw [Matrix.one_mul]
  exact matOf_tpow_mul_inv n

/-! ## 3. Cutting a wire network -/

/-- A wire crosses the cut `R` if exactly one of its endpoints lies in `R`. -/
def crossing (W : Wires Plane) (R : Set Plane) (i : W.E) : Prop :=
  (W.src i ∈ R) ≠ (W.dst i ∈ R)

/-- A wire is internal to `R` if both endpoints lie in `R`. -/
def inR (W : Wires Plane) (R : Set Plane) (i : W.E) : Prop := W.src i ∈ R ∧ W.dst i ∈ R

/-- A wire is internal to the complement of `R` if neither endpoint lies in `R`. -/
def outR (W : Wires Plane) (R : Set Plane) (i : W.E) : Prop := W.src i ∉ R ∧ W.dst i ∉ R

theorem inR_not_crossing {W : Wires Plane} {R : Set Plane} {i : W.E} (h : inR W R i) :
    ¬ crossing W R i := fun hc => hc (propext ⟨fun _ => h.2, fun _ => h.1⟩)

theorem outR_not_crossing {W : Wires Plane} {R : Set Plane} {i : W.E} (h : outR W R i) :
    ¬ crossing W R i := fun hc => hc (propext ⟨fun hs => absurd hs h.1, fun hd => absurd hd h.2⟩)

theorem outR_not_inR {W : Wires Plane} {R : Set Plane} {i : W.E} (h : outR W R i) :
    ¬ inR W R i := fun h' => h.1 h'.1

theorem outR_of_not_crossing_not_inR {W : Wires Plane} {R : Set Plane} {i : W.E}
    (h1 : ¬ crossing W R i) (h2 : ¬ inR W R i) : outR W R i := by
  have h1' : (W.src i ∈ R) = (W.dst i ∈ R) := not_ne_iff.mp h1
  by_cases hs : W.src i ∈ R
  · exact absurd ⟨hs, h1'.mp hs⟩ h2
  · exact ⟨hs, fun hd => hs (h1'.mpr hd)⟩

/-- The diagonal index of a labelling of the wires. -/
abbrev diag (W : Wires Plane) (v : ∀ i, W.alphabet i) : W.Index := fun i => (v i, v i)

theorem sum_tensor (W : Wires Plane) (g : W.Index → ℂ) :
    ∑ x : W.Index, W.tensor ℂ x * g x = ∑ v : ∀ i, W.alphabet i, g (diag W v) := by
  have htensor (x : W.Index) : W.tensor ℂ x = if ∀ i, (x i).1 = (x i).2 then 1 else 0 := by
    simp [Wires.tensor, tpi_apply, wire, Finset.prod_boole]
  calc ∑ x : W.Index, W.tensor ℂ x * g x
      = ∑ x : W.Index, if ∀ i, (x i).1 = (x i).2 then g x else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [htensor x]; split_ifs <;> simp
    _ = ∑ x ∈ Finset.univ.filter (fun x : W.Index => ∀ i, (x i).1 = (x i).2), g x := by
          rw [Finset.sum_filter]
    _ = ∑ x ∈ Finset.univ.image (diag W), g x := by
          congr 1
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro h
            exact ⟨fun i => (x i).1, funext fun i => Prod.ext rfl (h i)⟩
          · rintro ⟨v, rfl⟩ i
            rfl
    _ = ∑ v : ∀ i, W.alphabet i, g (diag W v) :=
          Finset.sum_image fun v _ v' _ h => funext fun i => (Prod.mk.inj (congrFun h i)).1

theorem rel_wires_iff (W : Wires Plane) (u : Plane) (x x' : W.Index) :
    W.layout.rel u x x' ↔ ∀ i, (u = W.src i → (x i).1 = (x' i).1) ∧
      (u = W.dst i → (x i).2 = (x' i).2) := by
  simp [Wires.layout, Layout.rel_pi, Layout.rel_prod, Layout.rel_atom]

theorem rel_pow_iff (n : ℕ) (u : Plane) (y y' : Fin n → Bool × Bool) :
    (posLayout.pow n).rel u y y' ↔ ∀ j, (u = (0 : Plane) → (y j).1 = (y' j).1) ∧
      (u = EuclideanSpace.single 0 (1 : ℝ) → (y j).2 = (y' j).2) := by
  simp [posLayout, Layout.rel_pi, Layout.rel_prod, Layout.rel_atom]

/-- The labels of a wire network split into the crossing labels and the labels internal to each
side of the cut. -/
def labelEquiv (W : Wires Plane) (R : Set Plane) :
    (∀ i, W.alphabet i) ≃
    (∀ i : {i : W.E // crossing W R i}, W.alphabet i.val) ×
    ((∀ i : {i : W.E // inR W R i}, W.alphabet i.val) ×
     (∀ i : {i : W.E // outR W R i}, W.alphabet i.val)) where
  toFun v := (fun i => v i.val, (fun i => v i.val, fun i => v i.val))
  invFun p i := if h : crossing W R i then p.1 ⟨i, h⟩
    else if h' : inR W R i then p.2.1 ⟨i, h'⟩
    else p.2.2 ⟨i, outR_of_not_crossing_not_inR h h'⟩
  left_inv v := by
    funext i
    by_cases h : crossing W R i
    · simp [h]
    · by_cases h' : inR W R i
      · simp [h, h']
      · simp [h, h']
  right_inv p := Prod.ext (funext fun i => by simp [i.property])
    (Prod.ext (funext fun i => by simp [inR_not_crossing i.property, i.property])
      (funext fun i => by simp [outR_not_crossing i.property, outR_not_inR i.property]))

theorem labelEquiv_symm_apply (W : Wires Plane) (R : Set Plane)
    (p : (∀ i : {i : W.E // crossing W R i}, W.alphabet i.val) ×
      ((∀ i : {i : W.E // inR W R i}, W.alphabet i.val) ×
       (∀ i : {i : W.E // outR W R i}, W.alphabet i.val))) (i : W.E) :
    (labelEquiv W R).symm p i = if h : crossing W R i then p.1 ⟨i, h⟩
      else if h' : inR W R i then p.2.1 ⟨i, h'⟩
      else p.2.2 ⟨i, outR_of_not_crossing_not_inR h h'⟩ := rfl

theorem labelEquiv_symm_eq_of_inR {W : Wires Plane} {R : Set Plane}
    (p : (∀ i : {i : W.E // crossing W R i}, W.alphabet i.val) ×
      ((∀ i : {i : W.E // inR W R i}, W.alphabet i.val) ×
       (∀ i : {i : W.E // outR W R i}, W.alphabet i.val))) {i : W.E} (h : inR W R i) :
    (labelEquiv W R).symm p i = p.2.1 ⟨i, h⟩ := by
  rw [labelEquiv_symm_apply, dite_eq_right (inR_not_crossing h), dite_eq_left h]

theorem labelEquiv_symm_eq_of_crossing {W : Wires Plane} {R : Set Plane}
    (p : (∀ i : {i : W.E // crossing W R i}, W.alphabet i.val) ×
      ((∀ i : {i : W.E // inR W R i}, W.alphabet i.val) ×
       (∀ i : {i : W.E // outR W R i}, W.alphabet i.val))) {i : W.E} (h : crossing W R i) :
    (labelEquiv W R).symm p i = p.1 ⟨i, h⟩ := by
  rw [labelEquiv_symm_apply, dite_eq_left h]

/-- **The cut bound.**  A tensor supplied by a wire network on the `n`-th power of the wire layout
factors through the labels of the wires crossing any cut that separates the two sites. -/
theorem exists_cut_factor (n : ℕ) (U : (Fin n → Bool × Bool) → ℂ) (W : Wires Plane)
    (hres : W.layout.Res (W.tensor ℂ) (posLayout.pow n) U) (R : Set Plane)
    (hs : (0 : Plane) ∈ R) (ht : EuclideanSpace.single 0 (1 : ℝ) ∉ R) :
    ∃ (X : Matrix (Fin n → Bool) (∀ i : {i : W.E // crossing W R i}, W.alphabet i.val) ℂ)
      (Y : Matrix (∀ i : {i : W.E // crossing W R i}, W.alphabet i.val) (Fin n → Bool) ℂ),
      X * Y = matOf n U := by
  rw [Layout.res_iff] at hres
  obtain ⟨f, hf, hU⟩ := hres
  obtain ⟨F, c, φ, hφ, hf_eq⟩ := hf
  let e := labelEquiv W R
  let yOf (a b : Fin n → Bool) : Fin n → Bool × Bool := fun j => (a j, b j)
  let a₀ : Fin n → Bool := fun _ => false
  let BC := ∀ i : {i : W.E // crossing W R i}, W.alphabet i.val
  let Vin := ∀ i : {i : W.E // inR W R i}, W.alphabet i.val
  let Vout := ∀ i : {i : W.E // outR W R i}, W.alphabet i.val
  let v_in₀ : Vin := fun i => Classical.arbitrary _
  let v_out₀ : Vout := fun i => Classical.arbitrary _
  -- the value of a site inside `R` depends only on the crossing labels, the labels internal to
  -- `R`, and the `s`-coordinate
  have hloc_in {u : Plane} (hu : u ∈ R) (v v' : ∀ i, W.alphabet i) (a b b' : Fin n → Bool)
      (hv : ∀ i, (inR W R i ∨ crossing W R i) → v i = v' i) :
      φ u (diag W v, yOf a b) = φ u (diag W v', yOf a b') := by
    apply hφ u
    refine ⟨?_, ?_⟩
    · rw [rel_wires_iff]; intro i
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hi : inR W R i ∨ crossing W R i := by
          by_cases hd : W.dst i ∈ R
          · exact Or.inl ⟨h ▸ hu, hd⟩
          · exact Or.inr (by simp [crossing, h ▸ hu, hd])
        exact hv i hi
      · have hi : inR W R i ∨ crossing W R i := by
          by_cases hsd : W.src i ∈ R
          · exact Or.inl ⟨hsd, h ▸ hu⟩
          · exact Or.inr (by simp [crossing, h ▸ hu, hsd])
        exact hv i hi
    · rw [rel_pow_iff]; intro j
      exact ⟨fun _ => rfl, fun h => absurd (show EuclideanSpace.single 0 (1 : ℝ) ∈ R from h ▸ hu) ht⟩
  -- the value of a site outside `R` depends only on the crossing labels, the labels internal to
  -- the complement, and the `t`-coordinate
  have hloc_out {u : Plane} (hu : u ∉ R) (v v' : ∀ i, W.alphabet i) (a a' b : Fin n → Bool)
      (hv : ∀ i, (outR W R i ∨ crossing W R i) → v i = v' i) :
      φ u (diag W v, yOf a b) = φ u (diag W v', yOf a' b) := by
    apply hφ u
    refine ⟨?_, ?_⟩
    · rw [rel_wires_iff]; intro i
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hi : outR W R i ∨ crossing W R i := by
          by_cases hd : W.dst i ∈ R
          · exact Or.inr (by simp [crossing, h ▸ hu, hd])
          · exact Or.inl ⟨fun hs' => hu (h ▸ hs'), hd⟩
        exact hv i hi
      · have hi : outR W R i ∨ crossing W R i := by
          by_cases hsd : W.src i ∈ R
          · exact Or.inr (by simp [crossing, h ▸ hu, hsd])
          · exact Or.inl ⟨hsd, fun hd => hu (h ▸ hd)⟩
        exact hv i hi
    · rw [rel_pow_iff]; intro j
      exact ⟨fun h => absurd hs (show (0 : Plane) ∉ R from h ▸ hu), fun _ => rfl⟩
  -- changing the labels internal to the far side does not change the near side
  have hext_in {k : BC} {v_in : Vin} {v_out v_out' : Vout} {i : W.E}
      (hi : inR W R i ∨ crossing W R i) :
      e.symm (k, (v_in, v_out)) i = e.symm (k, (v_in, v_out')) i := by
    rcases hi with hi | hi
    · rw [labelEquiv_symm_eq_of_inR _ hi, labelEquiv_symm_eq_of_inR _ hi]
    · rw [labelEquiv_symm_eq_of_crossing _ hi, labelEquiv_symm_eq_of_crossing _ hi]
  have hext_out {k : BC} {v_in v_in' : Vin} {v_out : Vout} {i : W.E}
      (hi : outR W R i ∨ crossing W R i) :
      e.symm (k, (v_in, v_out)) i = e.symm (k, (v_in', v_out)) i := by
    rcases hi with hi | hi
    · have hnc : ¬ crossing W R i := outR_not_crossing hi
      rw [labelEquiv_symm_apply, labelEquiv_symm_apply, dite_eq_right hnc, dite_eq_right hnc,
        dite_eq_right (outR_not_inR hi), dite_eq_right (outR_not_inR hi)]
    · rw [labelEquiv_symm_eq_of_crossing _ hi, labelEquiv_symm_eq_of_crossing _ hi]
  let P1 (k : BC) (v_in : Vin) (a : Fin n → Bool) : ℂ :=
    ∏ u ∈ F.filter (· ∈ R), φ u (diag W (e.symm (k, (v_in, v_out₀))), yOf a a₀)
  let P2 (k : BC) (v_out : Vout) (b : Fin n → Bool) : ℂ :=
    ∏ u ∈ F.filter (· ∉ R), φ u (diag W (e.symm (k, (v_in₀, v_out))), yOf a₀ b)
  refine ⟨Matrix.of fun a k => c * ∑ v_in : Vin, P1 k v_in a,
    Matrix.of fun k b => ∑ v_out : Vout, P2 k v_out b, ?_⟩
  ext a b
  simp only [Matrix.mul_apply, Matrix.of_apply, matOf]
  have hmat : U (yOf a b) = c * ∑ v : ∀ i, W.alphabet i, ∏ u ∈ F, φ u (diag W v, yOf a b) := by
    calc U (yOf a b) = ∑ x : W.Index, W.tensor ℂ x * f (x, yOf a b) := hU (yOf a b)
      _ = ∑ x : W.Index, c * (W.tensor ℂ x * ∏ u ∈ F, φ u (x, yOf a b)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hf_eq]; ring
      _ = c * ∑ x : W.Index, W.tensor ℂ x * ∏ u ∈ F, φ u (x, yOf a b) := by
          rw [← Finset.mul_sum]
      _ = c * ∑ v : ∀ i, W.alphabet i, ∏ u ∈ F, φ u (diag W v, yOf a b) := by
          rw [sum_tensor]
  have hsplit : ∑ v : ∀ i, W.alphabet i, ∏ u ∈ F, φ u (diag W v, yOf a b) =
      ∑ k : BC, (∑ v_in : Vin, P1 k v_in a) * (∑ v_out : Vout, P2 k v_out b) := by
    rw [← e.symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v_in _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v_out _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not F (· ∈ R)]
    congr 1
    · refine Finset.prod_congr rfl fun u hu => ?_
      exact hloc_in (Finset.mem_filter.mp hu).2 _ _ a b a₀ fun i hi => hext_in hi
    · refine Finset.prod_congr rfl fun u hu => ?_
      exact hloc_out (Finset.mem_filter.mp hu).2 _ _ a a₀ b fun i hi => hext_out hi
  change ∑ k : BC, (c * ∑ v_in : Vin, P1 k v_in a) * (∑ v_out : Vout, P2 k v_out b) = U (yOf a b)
  rw [hmat, hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- The number of labelings of the crossing wires is `2` to the total bit size of the crossing
wires. -/
theorem card_crossing (W : Wires Plane) (R : Set Plane) :
    (Fintype.card (∀ i : {i : W.E // crossing W R i}, W.alphabet i.val) : ℝ) =
      2 ^ (∑ i ∈ Finset.univ.filter (fun i : W.E => crossing W R i), bits (W.alphabet i)) := by
  rw [Fintype.card_pi, Nat.cast_prod]
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : W.E => crossing W R i),
      (Fintype.card (W.alphabet i) : ℝ)) =
      ∏ i : {i : W.E // crossing W R i}, (Fintype.card (W.alphabet i.val) : ℝ) :=
    Finset.prod_subtype _ (fun i => by simp) _
  have h2 : (∏ i ∈ Finset.univ.filter (fun i : W.E => crossing W R i),
      (Fintype.card (W.alphabet i) : ℝ)) =
      ∏ i ∈ Finset.univ.filter (fun i : W.E => crossing W R i), (2 : ℝ) ^ bits (W.alphabet i) :=
    Finset.prod_congr rfl fun i _ => (rpow_bits (W.alphabet i)).symm
  rw [← h1, h2, ← Real.rpow_sum_of_pos (by norm_num)]

/-! ## 4. A cheap cut exists -/

theorem ne_le_iff_min_max {x y τ : ℝ} : (x ≤ τ) ≠ (y ≤ τ) ↔ min x y ≤ τ ∧ τ < max x y := by
  constructor
  · intro h
    by_cases hx : x ≤ τ
    · have hy : ¬ y ≤ τ := fun hy => h (propext ⟨fun _ => hy, fun _ => hx⟩)
      have hxy : x ≤ y := le_trans hx (le_of_lt (lt_of_not_ge hy))
      exact ⟨le_trans (min_le_left x y) hx, by rw [max_eq_right hxy]; exact lt_of_not_ge hy⟩
    · have hy : y ≤ τ := by
        by_contra hy
        exact h (propext ⟨fun hx' => absurd hx' hx, fun hy' => absurd hy' hy⟩)
      have hyx : y ≤ x := le_trans hy (le_of_lt (lt_of_not_ge hx))
      exact ⟨le_trans (min_le_right x y) hy, by rw [max_eq_left hyx]; exact lt_of_not_ge hx⟩
  · rintro ⟨h1, h2⟩ h
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy] at h1
      rw [max_eq_right hxy] at h2
      exact absurd (h.mp h1) (not_le.mpr h2)
    · rw [min_eq_right hyx] at h1
      rw [max_eq_left hyx] at h2
      exact absurd (h.mpr h1) (not_le.mpr h2)

theorem max_sub_min_eq_abs (x y : ℝ) : max x y - min x y = |x - y| := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]

/-- A grid of `N` points in an interval of length `c - a` has at most `N (c - a) + 1` points. -/
theorem card_grid_le {N : ℕ} (hN : 0 < N) {a c : ℝ} (hac : a ≤ c) :
    (((Finset.range N).filter (fun k : ℕ => a ≤ (k : ℝ) / N ∧ (k : ℝ) / N < c)).card : ℝ) ≤
      N * (c - a) + 1 := by
  set S := (Finset.range N).filter (fun k : ℕ => a ≤ (k : ℝ) / N ∧ (k : ℝ) / N < c)
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ N * (c - a) := mul_nonneg (Nat.cast_nonneg N) (by linarith)
    linarith
  · have hsub : S ⊆ Finset.Ico (S.min' hS) (S.max' hS + 1) := by
      intro k hk
      rw [Finset.mem_Ico]
      exact ⟨Finset.min'_le S k hk, Nat.lt_succ_of_le (Finset.le_max' S k hk)⟩
    have hcard : S.card ≤ S.max' hS + 1 - S.min' hS := by
      calc S.card ≤ (Finset.Ico (S.min' hS) (S.max' hS + 1)).card := Finset.card_le_card hsub
        _ = S.max' hS + 1 - S.min' hS := Nat.card_Ico _ _
    have hmin : a ≤ (S.min' hS : ℝ) / N := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2.1
    have hmax : (S.max' hS : ℝ) / N < c := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2.2
    have hle : S.min' hS ≤ S.max' hS := Finset.min'_le S _ (Finset.max'_mem S hS)
    have h1 : ((S.max' hS : ℝ) - (S.min' hS : ℝ)) / N < c - a := by
      rw [sub_div]; linarith
    have h2 : ((S.max' hS : ℝ) - (S.min' hS : ℝ)) < N * (c - a) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < N)).mp h1
      linarith
    have h3 : ((S.card : ℕ) : ℝ) ≤ (S.max' hS : ℝ) + 1 - (S.min' hS : ℝ) := by
      have hcast : ((S.max' hS + 1 - S.min' hS : ℕ) : ℝ) = (S.max' hS : ℝ) + 1 - (S.min' hS : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have h4 : (S.card : ℝ) ≤ ((S.max' hS + 1 - S.min' hS : ℕ) : ℝ) := by exact_mod_cast hcard
      rwa [hcast] at h4
    linarith

/-- **A cheap cut exists.**  Among the `N` spheres around the first site, one of them is crossed
by wires of total bit size at most `cost + (total bit size) / N`. -/
theorem exists_sphere_cut (W : Wires Plane) (N : ℕ) (hN : 0 < N) :
    ∃ k ∈ Finset.range N,
      ∑ i ∈ Finset.univ.filter (fun i : W.E =>
          crossing W {u : Plane | dist u 0 ≤ (k : ℝ) / N} i), bits (W.alphabet i) ≤
        W.cost + (∑ i : W.E, bits (W.alphabet i)) / N := by
  let cap (k : ℕ) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i : W.E => crossing W {u : Plane | dist u 0 ≤ (k : ℝ) / N} i),
      bits (W.alphabet i)
  let d1 (i : W.E) : ℝ := min (dist (W.src i) 0) (dist (W.dst i) 0)
  let d2 (i : W.E) : ℝ := max (dist (W.src i) 0) (dist (W.dst i) 0)
  have hcross (i : W.E) (k : ℕ) :
      crossing W {u : Plane | dist u 0 ≤ (k : ℝ) / N} i ↔ d1 i ≤ (k : ℝ) / N ∧ (k : ℝ) / N < d2 i :=
    ne_le_iff_min_max
  have hsum : ∑ k ∈ Finset.range N, cap k ≤ N * W.cost + ∑ i : W.E, bits (W.alphabet i) := by
    calc ∑ k ∈ Finset.range N, cap k
        = ∑ k ∈ Finset.range N, ∑ i : W.E,
            (if crossing W {u : Plane | dist u 0 ≤ (k : ℝ) / N} i then bits (W.alphabet i) else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [cap, Finset.sum_filter]
      _ = ∑ i : W.E, ∑ k ∈ Finset.range N,
            (if crossing W {u : Plane | dist u 0 ≤ (k : ℝ) / N} i then bits (W.alphabet i) else 0) :=
            Finset.sum_comm
      _ = ∑ i : W.E, bits (W.alphabet i) *
            ((Finset.range N).filter (fun k : ℕ => d1 i ≤ (k : ℝ) / N ∧ (k : ℝ) / N < d2 i)).card := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            refine congrArg (fun s : Finset ℕ => bits (W.alphabet i) * (s.card : ℝ)) ?_
            ext k
            simp only [Finset.mem_filter, hcross i k]
      _ ≤ ∑ i : W.E, bits (W.alphabet i) * (N * (d2 i - d1 i) + 1) := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (bits_nonneg _)
            exact card_grid_le hN (le_trans (min_le_left _ _) (le_max_left _ _))
      _ ≤ ∑ i : W.E, bits (W.alphabet i) * (N * dist (W.src i) (W.dst i) + 1) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (bits_nonneg _)
            have hlen : d2 i - d1 i ≤ dist (W.src i) (W.dst i) := by
              rw [max_sub_min_eq_abs]
              exact abs_dist_sub_le (W.src i) (W.dst i) 0
            have hN' : (N : ℝ) * (d2 i - d1 i) ≤ (N : ℝ) * dist (W.src i) (W.dst i) :=
              mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg N)
            linarith
      _ = N * W.cost + ∑ i : W.E, bits (W.alphabet i) := by
            simp only [Wires.cost, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.range N) cap ⟨0, Finset.mem_range.mpr hN⟩
  refine ⟨k, hk, ?_⟩
  have hNle : N * cap k ≤ ∑ k' ∈ Finset.range N, cap k' := by
    have := Finset.card_nsmul_le_sum (Finset.range N) cap (cap k) (fun k' hk' => hmin k' hk')
    simpa [Finset.card_range, nsmul_eq_mul] using this
  have h1 : cap k ≤ (N * W.cost + ∑ i : W.E, bits (W.alphabet i)) / N := by
    have : N * cap k ≤ N * W.cost + ∑ i : W.E, bits (W.alphabet i) := hNle.trans hsum
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc cap k ≤ (N * W.cost + ∑ i : W.E, bits (W.alphabet i)) / N := h1
    _ = W.cost + (∑ i : W.E, bits (W.alphabet i)) / N := by
        rw [add_div, mul_div_cancel_left₀ _ (by positivity)]

/-- **The supply bound.**  A tensor supplied at price `P` on the `n`-th power of the wire layout
factors through an index set of size at most `2^(P+δ)`, for every `δ > 0`. -/
theorem supply_factor (n : ℕ) (U : (Fin n → Bool × Bool) → ℂ) (P δ : ℝ) (hδ : 0 < δ)
    (h : Supply (posLayout.pow n) U P) :
    ∃ (K : Type) (_ : Fintype K) (X : Matrix (Fin n → Bool) K ℂ) (Y : Matrix K (Fin n → Bool) ℂ),
      X * Y = matOf n U ∧ (Fintype.card K : ℝ) ≤ 2 ^ (P + δ) := by
  obtain ⟨W, hcost, hres⟩ := h
  let B : ℝ := ∑ i : W.E, bits (W.alphabet i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => bits_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt (max (B / δ) 0)
  have hN0 : 0 < N := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hN)
  have hBN : B / (N : ℝ) ≤ δ := by
    have h1 : B / δ < N := lt_of_le_of_lt (le_max_left _ _) hN
    have h2 : B < δ * (N : ℝ) := by
      have h' : B < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp h1
      rwa [mul_comm] at h'
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨k, hk, hcap⟩ := exists_sphere_cut W N hN0
  let R : Set Plane := {u | dist u 0 ≤ (k : ℝ) / N}
  have hs : (0 : Plane) ∈ R := by
    simp only [R, Set.mem_ofPred_eq, dist_self]
    exact div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
  have ht : EuclideanSpace.single 0 (1 : ℝ) ∉ R := by
    intro hmem
    have hk1 : (k : ℝ) / N < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast (Finset.mem_range.mp hk)
    have hd : dist (EuclideanSpace.single 0 (1 : ℝ) : Plane) (0 : Plane) = 1 := by
      rw [dist_comm]; exact posLayout_dist
    have : dist (EuclideanSpace.single 0 (1 : ℝ) : Plane) 0 ≤ (k : ℝ) / N := hmem
    linarith
  obtain ⟨X, Y, hXY⟩ := exists_cut_factor n U W hres R hs ht
  refine ⟨_, inferInstance, X, Y, hXY, ?_⟩
  rw [card_crossing]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (hcap.trans (add_le_add hcost hBN))

/-! ## 5. The refutation -/

/-- **The grid atom `2^{i.1 ∧ i.2}` is not cheap at price `1/2` on the wire layout.** -/
theorem not_tp_gridT : ¬ TP posLayout gridT (1 / 2) := by
  intro h
  have hε := h (1 / 8) (by norm_num)
  obtain ⟨n, hn, hs⟩ := ((Filter.eventually_ge_atTop 1).and hε).exists
  obtain ⟨I, _, U, hcard, hU, hsum⟩ := hs
  choose K fK X Y hXY hK using fun i =>
    supply_factor n (U i) ((1 / 2 + 1 / 8) * n) ((1 / 8) * n) (by positivity) (hU i)
  let (i : I) : Fintype (K i) := fK i
  let K' := Σ i : I, K i
  let X' : Matrix (Fin n → Bool) K' ℂ := fun a p => X p.1 a p.2
  let Y' : Matrix K' (Fin n → Bool) ℂ := fun p b => Y p.1 p.2 b
  have hfac : X' * Y' = matOf n (tpow gridT n) := by
    ext a b
    rw [Matrix.mul_apply]
    change ∑ p : K', X p.1 a p.2 * Y p.1 p.2 b = matOf n (tpow gridT n) a b
    rw [Fintype.sum_sigma]
    have h2 : ∀ i : I, ∑ k : K i, X i a k * Y i k b = matOf n (U i) a b := fun i => by
      rw [← Matrix.mul_apply, hXY i]
    simp_rw [h2]
    have h3 : ∑ i : I, matOf n (U i) a b = matOf n (∑ i : I, U i) a b := by
      simp [matOf, Finset.sum_apply]
    rw [h3, hsum]
  have hrank : (matOf n (tpow gridT n)).rank ≤ Fintype.card K' :=
    (MatrixApprox.rank_le_iff_factor _).mpr ⟨X', Y', hfac⟩
  have hcard' : (Fintype.card K' : ℝ) ≤
      (2 : ℝ) ^ ((1 / 8 : ℝ) * n) *
        (2 : ℝ) ^ ((1 / 2 + 1 / 8 : ℝ) * n + (1 / 8 : ℝ) * n) := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    calc ∑ i : I, (Fintype.card (K i) : ℝ)
        ≤ ∑ _i : I, (2 : ℝ) ^ ((1 / 2 + 1 / 8 : ℝ) * n + (1 / 8 : ℝ) * n) :=
          Finset.sum_le_sum fun i _ => hK i
      _ = (Fintype.card I : ℝ) * (2 : ℝ) ^ ((1 / 2 + 1 / 8 : ℝ) * n + (1 / 8 : ℝ) * n) := by simp
      _ ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) * n) *
            (2 : ℝ) ^ ((1 / 2 + 1 / 8 : ℝ) * n + (1 / 8 : ℝ) * n) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  have hfull : (2 : ℝ) ^ (n : ℝ) ≤ (matOf n (tpow gridT n)).rank := by
    have h1 : (Fintype.card (Fin n → Bool) : ℝ) ≤ (matOf n (tpow gridT n)).rank :=
      Nat.cast_le.mpr (card_le_rank_tpow n)
    have h2 : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        Real.rpow_natCast]
    linarith
  have hchain : (2 : ℝ) ^ (n : ℝ) ≤
      (2 : ℝ) ^ ((1 / 8 : ℝ) * n) * (2 : ℝ) ^ ((1 / 2 + 1 / 8 : ℝ) * n + (1 / 8 : ℝ) * n) := by
    have : (2 : ℝ) ^ (n : ℝ) ≤ (Fintype.card K' : ℝ) := hfull.trans (Nat.cast_le.mpr hrank)
    exact this.trans hcard'
  rw [← Real.rpow_add (by norm_num)] at hchain
  have hlt : (1 / 8 : ℝ) * n + ((1 / 2 + 1 / 8 : ℝ) * n + (1 / 8 : ℝ) * n) < (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    linarith
  have hlt' : (2 : ℝ) ^ ((1 / 8 : ℝ) * n + ((1 / 2 + 1 / 8 : ℝ) * n + (1 / 8 : ℝ) * n)) <
      (2 : ℝ) ^ (n : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hlt
  linarith

/-- **The B3b target for `posInstance` is false.**  Not every `{1,2}`-valued function on
`Bool × Bool` is cheap at price `1/2` on the wire layout: the grid atom `2^{i.1 ∧ i.2}` is not. -/
theorem not_B3bTarget :
    ¬ (∀ a ∈ geomGrid (Bool × Bool) 1,
        TP posLayout ((idLift (Bool × Bool)).act (fun i => (a i : ℂ))) (1 / 2)) := by
  intro h
  have hT : TP posLayout gridT (1 / 2) := by
    have := h gridAtom gridAtom_mem
    rwa [idLift_act, ← gridT_eq_cast] at this
  exact not_tp_gridT hT

/-! ## 6. The instance of MA11-B3a -/

/-- The hypotheses of `Multiplicity.lift` (`Dual/Spec.lean:56-71`), bundled with the width `W` of
the proposed geometric grid; copied from `ma11b3a_smoke.lean`. -/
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

namespace B3Instance

variable {I X : Type} (S : B3Instance I X)

/-- The actual cheap base locus of the assembler: atoms of house `≤ 2^B` whose lifted conjugates
are `TP`-cheap at price `w − g`. -/
def cheapBase : Set (I → qbar) :=
  {a | Atom (fun T => TP S.L (S.E.act T)) S.B (S.w - S.g) a}

/-- The cheap-locus containment claimed by MA11-B3. -/
def containment : Prop :=
  ∀ a ∈ geomGrid I S.W, a ∈ S.cheapBase

end B3Instance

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

/-- The nondegenerate instance of the source's hypotheses of MA11-B3a: one wire of price `1`, the
identity lift, `g = 1/2`, so `w − g = 1/2 > 0`. -/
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

/-- The grid atom `2^{i.1 ∧ i.2}` is not in the cheap base locus at price `1/2`. -/
theorem not_atom_gridAtom :
    ¬ Atom (fun T => TP posLayout ((idLift (Bool × Bool)).act T)) 100 (1 / 2) gridAtom := by
  intro h
  have hcheap := h.cheap qbar.val.toRingHom
  rw [idLift_act] at hcheap
  apply not_tp_gridT
  have heq : (qbar.val.toRingHom ∘ gridAtom) = gridT := by
    funext i
    by_cases hi : i.1 && i.2
    · simp [gridT, gridAtom, hi]; norm_cast
    · simp [gridT, gridAtom, hi]
  rwa [heq] at hcheap

/-- **The containment of MA11-B3 is false for `posInstance`.**  The geometric grid of width `1` is
not contained in the cheap base locus at price `w − g = 1/2`. -/
theorem posInstance_not_containment : ¬ posInstance.containment := by
  intro h
  have hmem : Atom (fun T => TP posLayout ((idLift (Bool × Bool)).act T)) 100
      (posInstance.w - posInstance.g) gridAtom := h gridAtom gridAtom_mem
  have hprice : posInstance.w - posInstance.g = 1 / 2 := by norm_num [posInstance]
  rw [hprice] at hmem
  exact not_atom_gridAtom hmem

/-! ## 7. Axioms -/

#print axioms MA11B3b.not_tp_gridT
#print axioms MA11B3b.not_B3bTarget
#print axioms MA11B3b.posInstance_not_containment


end MA11B3b
