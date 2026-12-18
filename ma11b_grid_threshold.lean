import Mathlib
import ma4_root_degree
import ma10_bridge

/-!
# MA11-B: the assembler's conclusion has no uniform threshold

`ATG.md` MA11.1 §2 leaves open whether the existential probe conclusion of
`Multiplicity.assemblyStep` (`Dual/Multiplicity.lean:533`), or a specialized variant, admits
uniform or adequately controlled thresholds as the character format varies with `N`.  MA11.1
Lemma MA11-A only shows that the *current proof* of that conclusion passes through the library's
span-compression step, whose threshold is at least `card X / 2^(1+g/404)`; a different proof, a
growing price gap `g(N)`, a lift onto a bounded `X`, or a specialized assembler could in principle
avoid it.

This file closes that question in the negative, for the conclusion itself rather than for one
proof of it.  The assembler's conclusion (restated in `AssemblerHolds` below) asks for an integral
probe `f : (Fin n → I) → ℤ` with

```text
|f i| ≤ 2^(C·n),   splitDot f 0 Y Y ≠ 0,   PairVanishes f θ a b  for all cheap pairs (a, b).
```

The order-zero part of `PairVanishes` says exactly that the degree-`n` form
`F(x) = Σ_i f(i)·∏_k x(i_k)` vanishes on every cheap base atom `a`.  But `F` has degree at most
`n` in each coordinate, so it cannot vanish on a grid with `n + 1` points in each coordinate
without vanishing identically (`form_eq_zero_of_grid`).  Consequently

* no probe satisfying the conclusion exists at copy number `n` if the cheap base locus contains
  a grid of side `n + 1` (`not_assemblerHolds_of_grid`);
* the copy number therefore exceeds the side of every grid inside the cheap locus — in
  particular the integer box `{0,…,W}^I` (`not_assemblerHolds_of_box`) and the geometric grid
  `{1,2,4,…,2^W}^I` (`not_assemblerHolds_of_geom_grid`);
* since the geometric grid `{1,2,…,2^W}^I` consists of algebraic integers of house `2^W` whose
  degree-`n` tensor powers take at most `W·n + 1` distinct values, it is cheap at every price
  level `> 0` in the library's supply-based price model, so the cheap locus contains it up to the
  house bound `e^H`.  Hence the copy number must exceed `log₂ e^H = H / log 2`
  (`assembler_requires_copy_gt_logb_house`);
* for the character format `I = Chars(N) ⊕ {1}` the house bound dominates the entries of the
  direction leg `b(χ) = conj P_χ`, and `|P_{χ₀}| ≥ log(N/2)` by Bertrand's postulate, so the
  threshold exceeds `log₂ log(N/2)` and is unbounded as `N → ∞`
  (`character_format_copy_gt_logb_log`).

None of this uses the coefficient-height bound, the symmetry of the probe, the price gap, the
lift, or anything about the proof: it is a property of the conclusion.  A specialized assembler
that keeps the cheap-locus vanishing is obstructed in exactly the same way; one that gives up the
vanishing on all but finitely many cheap atoms is no longer an assembler and no longer feeds
`PairVanishes.far` / `mesh_separate`.

The definitions `splitPower` / `splitDot` are the ones of `ma4_root_degree.lean`
(namespace `B1B1Port.MA4`), and `Pchi` is the one of `ma10_bridge.lean`
(namespace `B1B1Port.MA10`); `PairVanishes` and the assembler's conclusion are restated here
because nothing is imported from `openai/math`.

Check with (from the repository root):

```text
lake env lean ma11b_grid_threshold.lean
```
-/

namespace B1B1Port.MA11B

open Polynomial Finset Filter
open scoped BigOperators
open B1B1Port.MA4 B1B1Port.MA10

noncomputable section

/-! ## The form of a probe -/

/-- The degree-`n` form of a probe `f` on a format `I`: `F(x) = Σ_i f(i)·∏_k x(i_k)`. -/
def form {I R : Type} [Fintype I] [CommRing R] {n : ℕ} (f : (Fin n → I) → ℤ) (x : I → R) : R :=
  ∑ i : Fin n → I, (f i : R) * ∏ k : Fin n, x (i k)

/-- `splitDot f 0 a b` is the value of the form of `f` at `a`; it does not depend on `b`. -/
theorem splitDot_zero_eq_form {I R : Type} [Fintype I] [CommRing R] {n : ℕ}
    (f : (Fin n → I) → ℤ) (a b : I → R) : splitDot f 0 a b = form f a := by
  unfold splitDot form
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold splitPower
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp

/-! ## The grid lemma -/

/-- **Grid lemma.** A probe form of degree `n` that vanishes on a grid with at least `n + 1`
points in every coordinate vanishes identically. -/
theorem form_eq_zero_of_grid {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] [IsDomain R]
    {n : ℕ} (f : (Fin n → I) → ℤ) (S : I → Finset R) (hS : ∀ i, n + 1 ≤ (S i).card)
    (hvan : ∀ x : I → R, (∀ i, x i ∈ S i) → form f x = 0) (y : I → R) :
    form f y = 0 := by
  have hmain : ∀ (J : Finset I) (c : I → R),
      (∀ x : I → R, (∀ i, i ∉ J → x i = c i) → (∀ i ∈ J, x i ∈ S i) → form f x = 0) →
      (∀ x : I → R, (∀ i, i ∉ J → x i = c i) → form f x = 0) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro c hc x hx
      exact hc x hx (fun i hi => absurd hi (Finset.notMem_empty i))
    | insert j J' hj ih =>
      intro c hc x hx
      -- apply the induction hypothesis to the base point `x` itself
      refine ih x (fun z hz hzS => ?_) x (fun _ _ => rfl)
      -- the form of `f` along the `j`-th coordinate, as a polynomial of degree `≤ n`
      let q : R[X] := ∑ i : Fin n → I,
        C (f i : R) * ∏ k : Fin n, (if i k = j then X else C (z (i k)))
      have hqeval : ∀ t : R, q.eval t = form f (Function.update z j t) := by
        intro t
        simp only [q, form, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hik : i k = j
        · simp [hik]
        · simp [hik]
      have hqdeg : q.natDegree ≤ n := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        calc (∑ k : Fin n, (if i k = j then (X : R[X]) else C (z (i k))).natDegree)
          _ ≤ ∑ _k : Fin n, 1 := by
              refine Finset.sum_le_sum fun k _ => ?_
              split_ifs
              · exact Polynomial.natDegree_X_le
              · simp
          _ = n := by simp
      have hq0 : q = 0 := by
        refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q (S j) ?_ ?_
        · intro t ht
          rw [hqeval t]
          refine hc (Function.update z j t) ?_ ?_
          · intro i hi
            have hij : i ≠ j := fun h => hi (Finset.mem_insert.mpr (Or.inl h))
            have hiJ' : i ∉ J' := fun h => hi (Finset.mem_insert.mpr (Or.inr h))
            rw [Function.update_of_ne hij]
            exact (hz i hiJ').trans (hx i hi)
          · intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · simp [ht]
            · rw [Function.update_of_ne (fun h : i = j => hj (by rwa [← h]))]
              exact hzS i hi'
        · exact lt_of_le_of_lt hqdeg (by have := hS j; omega)
      have hself : form f z = q.eval (z j) := by
        rw [hqeval (z j), Function.update_eq_self]
      rw [hself, hq0, Polynomial.eval_zero]
  have h1 := hmain Finset.univ y (fun x _ hx => hvan x (fun i => hx i (Finset.mem_univ i))) y
  exact h1 (fun i hi => absurd (Finset.mem_univ i) hi)

/-- The grid lemma in terms of `splitDot`: a probe whose order-zero coefficient vanishes on a
grid of side `n + 1` vanishes at every point. -/
theorem splitDot_zero_eq_zero_of_grid {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (f : (Fin n → I) → ℤ) (S : I → Finset ℂ) (hS : ∀ i, n + 1 ≤ (S i).card)
    (hvan : ∀ x : I → ℂ, (∀ i, x i ∈ S i) → splitDot f 0 x x = 0) (y : I → ℂ) :
    splitDot f 0 y y = 0 := by
  rw [splitDot_zero_eq_form]
  refine form_eq_zero_of_grid f S hS (fun x hx => ?_) y
  rw [← splitDot_zero_eq_form f x x]
  exact hvan x hx

/-! ## The assembler's conclusion, restated -/

/-- The library's `PairVanishes` (`Dual/SplitPower.lean:124`): all split-power coefficients of
order `j ≤ θ·n` vanish. -/
def PairVanishes {I R : Type} [Fintype I] [CommRing R] {n : ℕ}
    (f : (Fin n → I) → ℤ) (θ : ℝ) (a b : I → R) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ θ * n → splitDot f j a b = 0

/-- The existential probe conclusion of `Multiplicity.assemblyStep` at copy number `n`
(`Dual/Multiplicity.lean:533`, class field `Multiplicity.lift` at `Dual/Spec.lean:56-71`),
restated: there is an integral probe `f` with coefficient height `|f i| ≤ 2^(C·n)`
(`C = 10^6·B·h/g`), nonvanishing at the integer target `Y`, and `PairVanishes f θ a b` for every
cheap base `a ∈ A` and every cheap direction `b ∈ B`. -/
def AssemblerHolds (I : Type) [Fintype I] (n : ℕ) (θ C : ℝ) (Y : I → ℤ)
    (A B : Set (I → ℂ)) : Prop :=
  ∃ f : (Fin n → I) → ℤ,
    (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (C * n)) ∧
    splitDot f 0 (fun i => (Y i : ℂ)) (fun i => (Y i : ℂ)) ≠ 0 ∧
    ∀ a ∈ A, ∀ b ∈ B, PairVanishes f θ a b

/-! ## The grid obstruction -/

/-- **Grid obstruction.** If the cheap base locus contains a grid with at least `n + 1` points in
every coordinate, the assembler's conclusion cannot hold at copy number `n`. -/
theorem not_assemblerHolds_of_grid {I : Type} [Fintype I] [DecidableEq I]
    {n : ℕ} {θ C : ℝ} {Y : I → ℤ} {A B : Set (I → ℂ)}
    (S : I → Finset ℂ) (hS : ∀ i, n + 1 ≤ (S i).card)
    (hA : ∀ x : I → ℂ, (∀ i, x i ∈ S i) → x ∈ A)
    (hθ : 0 ≤ θ) (hB : B.Nonempty) :
    ¬ AssemblerHolds I n θ C Y A B := by
  rintro ⟨f, _, hne, hvan⟩
  obtain ⟨b, hb⟩ := hB
  have hgrid : ∀ x : I → ℂ, (∀ i, x i ∈ S i) → form f x = 0 := by
    intro x hx
    have h0 : splitDot f 0 x b = 0 :=
      hvan x (hA x hx) b hb 0 (mul_nonneg hθ (Nat.cast_nonneg n))
    rwa [splitDot_zero_eq_form] at h0
  have hy : form f (fun i => (Y i : ℂ)) = 0 :=
    form_eq_zero_of_grid f S hS hgrid (fun i => (Y i : ℂ))
  apply hne
  rwa [splitDot_zero_eq_form]

/-- **Integer-box obstruction.** If the cheap base locus contains the box `{0,…,W}^I`, the
assembler's conclusion cannot hold at any copy number `n ≤ W`. -/
theorem not_assemblerHolds_of_box (I : Type) [Fintype I] [DecidableEq I] (n W : ℕ)
    {θ C : ℝ} {Y : I → ℤ} {A B : Set (I → ℂ)} (hW : n ≤ W)
    (hA : ∀ x : I → ℕ, (∀ i, x i ∈ Finset.range (W + 1)) → (fun i => (x i : ℂ)) ∈ A)
    (hθ : 0 ≤ θ) (hB : B.Nonempty) :
    ¬ AssemblerHolds I n θ C Y A B := by
  let S : I → Finset ℂ := fun _ => (Finset.range (W + 1)).map ⟨fun t : ℕ => (t : ℂ),
    Nat.cast_injective⟩
  refine not_assemblerHolds_of_grid S ?_ ?_ hθ hB
  · intro i
    simp [S, Finset.card_map]
    omega
  · intro x hx
    have hex : ∀ i, ∃ t : ℕ, t ∈ Finset.range (W + 1) ∧ (t : ℂ) = x i := by
      intro i
      simpa [S, Finset.mem_map] using hx i
    choose y hy using hex
    have hyeq : (fun i : I => (y i : ℂ)) = x := funext fun i => (hy i).2
    rw [← hyeq]
    exact hA y fun i => (hy i).1

/-- **Geometric-grid obstruction.** If the cheap base locus contains the grid
`{1,2,4,…,2^W}^I`, the assembler's conclusion cannot hold at any copy number `n ≤ W`. -/
theorem not_assemblerHolds_of_geom_grid (I : Type) [Fintype I] [DecidableEq I] (n W : ℕ)
    {θ C : ℝ} {Y : I → ℤ} {A B : Set (I → ℂ)} (hW : n ≤ W)
    (hA : ∀ x : I → ℕ, (∀ i, x i ∈ Finset.range (W + 1)) → (fun i => ((2 : ℂ) ^ (x i))) ∈ A)
    (hθ : 0 ≤ θ) (hB : B.Nonempty) :
    ¬ AssemblerHolds I n θ C Y A B := by
  let S : I → Finset ℂ := fun _ => (Finset.range (W + 1)).image (fun t : ℕ => (2 : ℂ) ^ t)
  have hinj : Function.Injective (fun t : ℕ => (2 : ℂ) ^ t) := by
    intro a b hab
    have hnat : (Nat.cast ((2 : ℕ) ^ a) : ℂ) = (Nat.cast ((2 : ℕ) ^ b) : ℂ) := by
      rw [Nat.cast_pow, Nat.cast_pow]
      exact hab
    exact Nat.pow_right_injective (by norm_num : 1 < 2) (Nat.cast_injective hnat)
  refine not_assemblerHolds_of_grid S ?_ ?_ hθ hB
  · intro i
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    omega
  · intro x hx
    have hex : ∀ i, ∃ t : ℕ, t ∈ Finset.range (W + 1) ∧ (2 : ℂ) ^ t = x i := by
      intro i
      simpa [S, Finset.mem_image] using hx i
    choose y hy using hex
    have hyeq : (fun i : I => ((2 : ℂ) ^ (y i))) = x := funext fun i => (hy i).2
    rw [← hyeq]
    exact hA y fun i => (hy i).1

/-! ## Tensor supply of the two grids -/

/-- The tensor supply of an atom `a` at degree `n`: the set of values of the products
`∏_k a(i_k)` over all words `i : Fin n → I`.  In the library's price model (`TP`, "short supply
of tensor powers") the price of an atom is the logarithm of this cardinality per copy. -/
def tensorSupply {I R : Type} [Fintype I] [DecidableEq R] [CommRing R] (n : ℕ) (a : I → R) :
    Finset R :=
  Finset.univ.image (fun i : Fin n → I => ∏ k : Fin n, a (i k))

private lemma prod_pow_eq_pow_sum' {R : Type*} [CommMonoid R] (c : R) {n : ℕ} (t : Fin n → ℕ) :
    (∏ k : Fin n, c ^ (t k)) = c ^ (∑ k : Fin n, t k) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih, pow_add]

/-- The geometric grid `{1,2,4,…,2^W}^I` has degree-`n` tensor supply at most `W·n + 1`, so its
per-copy supply rate is `(W·n+1)^(1/n) → 1`: it is cheap at every positive price level, however
small the price gap `g` is. -/
theorem tensorSupply_geom_grid_le {I : Type} [Fintype I] [DecidableEq I] (n W : ℕ)
    (a : I → ℂ) (ha : ∀ i, ∃ t ∈ Finset.range (W + 1), a i = (2 : ℂ) ^ t) :
    (tensorSupply n a).card ≤ W * n + 1 := by
  have hsub : tensorSupply n a ⊆ (Finset.range (W * n + 1)).image (fun s : ℕ => (2 : ℂ) ^ s) := by
    intro v hv
    simp only [tensorSupply, Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨i, rfl⟩ := hv
    choose t ht using ha
    refine Finset.mem_image.mpr ⟨∑ k : Fin n, t (i k), Finset.mem_range.mpr ?_, ?_⟩
    · have hle : ∑ k : Fin n, t (i k) ≤ W * n := by
        calc ∑ k : Fin n, t (i k) ≤ ∑ _k : Fin n, W :=
              Finset.sum_le_sum fun k _ =>
                Nat.lt_succ_iff.mp (Finset.mem_range.mp (ht (i k)).1)
          _ = W * n := by simp [Nat.mul_comm]
      omega
    · rw [← prod_pow_eq_pow_sum']
      exact Finset.prod_congr rfl fun k _ => (ht (i k)).2.symm
  calc (tensorSupply n a).card
    _ ≤ ((Finset.range (W * n + 1)).image (fun s : ℕ => (2 : ℂ) ^ s)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (W * n + 1)).card := Finset.card_image_le
    _ = W * n + 1 := Finset.card_range _

/-- The integer box `{0,…,W}^I` has degree-`n` tensor supply at most `W^n + 1`, so its per-copy
supply rate is at most `W + 1`, independently of `n`. -/
theorem tensorSupply_box_le {I : Type} [Fintype I] [DecidableEq I] (n W : ℕ)
    (a : I → ℕ) (ha : ∀ i, a i ∈ Finset.range (W + 1)) :
    (tensorSupply n (fun i => (a i : ℂ))).card ≤ W ^ n + 1 := by
  have hsub : tensorSupply n (fun i => (a i : ℂ)) ⊆
      (Finset.range (W ^ n + 1)).map ⟨fun s : ℕ => (s : ℂ), Nat.cast_injective⟩ := by
    intro v hv
    simp only [tensorSupply, Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨i, rfl⟩ := hv
    refine Finset.mem_map.mpr ⟨∏ k : Fin n, a (i k), Finset.mem_range.mpr ?_, ?_⟩
    · have hle : ∏ k : Fin n, a (i k) ≤ ∏ _k : Fin n, W :=
        Finset.prod_le_prod₀ (fun k _ => Nat.zero_le _)
          (fun k _ => Nat.lt_succ_iff.mp (Finset.mem_range.mp (ha (i k))))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      omega
    · simp [Nat.cast_prod]
  calc (tensorSupply n (fun i => (a i : ℂ))).card
    _ ≤ ((Finset.range (W ^ n + 1)).map ⟨fun s : ℕ => (s : ℂ), Nat.cast_injective⟩).card :=
        Finset.card_le_card hsub
    _ = (Finset.range (W ^ n + 1)).card := Finset.card_map _
    _ = W ^ n + 1 := Finset.card_range _

/-! ## The house obstruction -/

/-- **House obstruction.** If the cheap base locus contains every atom with integer coordinates in
`[1, e^H]` — which holds in the library's supply-based price model, since the geometric grid
`{1,2,…,2^W}^I` has house `2^W` and its degree-`n` tensor powers take at most `W·n + 1` distinct
values — then the copy number exceeds `log₂ e^H = H / log 2`. -/
theorem assembler_requires_copy_gt_logb_house (I : Type) [Fintype I] [DecidableEq I]
    (n : ℕ) {θ C H : ℝ} {Y : I → ℤ} {A B : Set (I → ℂ)}
    (hθ : 0 ≤ θ) (hB : B.Nonempty) (hH : 0 ≤ H)
    (hA : ∀ x : I → ℕ, (∀ i, (2 : ℝ) ^ (x i) ≤ Real.exp H) → (fun i => ((2 : ℂ) ^ (x i))) ∈ A) :
    AssemblerHolds I n θ C Y A B → Real.logb 2 (Real.exp H) < n := by
  intro h
  by_contra hn
  have hn' : n ≤ Real.logb 2 (Real.exp H) := le_of_not_gt hn
  rw [Real.logb, Real.log_exp] at hn'
  set W : ℕ := ⌊H / Real.log 2⌋₊
  have hnW : n ≤ W := (Nat.le_floor_iff (by positivity)).mpr hn'
  have hW : (W : ℝ) ≤ H / Real.log 2 := Nat.floor_le (by positivity)
  have h2W : (2 : ℝ) ^ W ≤ Real.exp H := by
    have h1 : (W : ℝ) * Real.log 2 ≤ H :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < Real.log 2)).mp hW
    have h2 : (2 : ℝ) ^ W = Real.exp ((W : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2]
    exact Real.exp_le_exp.mpr h1
  exact not_assemblerHolds_of_geom_grid I n W hnW
    (fun x hx => hA x fun i => le_trans (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (hx i)))) h2W) hθ hB h

/-! ## No uniform threshold -/

/-- **No uniform threshold.** If the cheap base locus of a family of formats contains, for each
`N`, a box `{0,…,W N}^(I N)` and `W N → ∞`, then the threshold of the assembler's conclusion is
unbounded along the family. -/
theorem no_uniform_threshold (I : ℕ → Type) [∀ N, Fintype (I N)] [∀ N, DecidableEq (I N)]
    (θ C : ℝ) (Y : ∀ N, I N → ℤ) (A B : ∀ N, Set (I N → ℂ)) (W : ℕ → ℕ)
    (hW : Tendsto (fun N => (W N : ℝ)) atTop atTop)
    (hgrid : ∀ N, ∀ x : I N → ℕ, (∀ i, x i ∈ Finset.range (W N + 1)) →
      (fun i => (x i : ℂ)) ∈ A N)
    (hθ : 0 ≤ θ) (hB : ∀ N, (B N).Nonempty) :
    ∀ n₀ : ℕ, ∃ N, n₀ ≤ W N ∧
      ∀ n, n ≤ W N → ¬ AssemblerHolds (I N) n θ C (Y N) (A N) (B N) := by
  intro n₀
  obtain ⟨N, hN⟩ := (hW.eventually (eventually_ge_atTop (n₀ : ℝ))).exists
  refine ⟨N, by exact_mod_cast hN, fun n hn => ?_⟩
  exact not_assemblerHolds_of_box (I N) n (W N) hn (hgrid N) hθ (hB N)

/-! ## The character format -/

/-- The principal-character entry of the direction leg is at least `log(N/2)`: by Bertrand's
postulate there is a prime `p` with `N/2 < p < N`, and `p` is coprime to `N`. -/
theorem norm_Pchi_one_ge {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) :
    Real.log (N / 2 : ℝ) ≤ ‖Pchi N (1 : DirichletCharacter ℂ N)‖ := by
  classical
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (N / 2) (by omega)
  have h2 : 2 * (N / 2) = N := Nat.two_mul_div_two_of_even hEven
  have hpN : p < N := by
    rcases lt_or_eq_of_le (hp2.trans_eq h2) with h | h
    · exact h
    · exfalso
      have hprime : Nat.Prime N := h ▸ hp
      rcases hprime.eq_one_or_self_of_dvd 2 (by omega : 2 ∣ N) with h2' | h2' <;> omega
  have hNlt : N < 2 * p := by omega
  have hcop : p.Coprime N := by
    rw [hp.coprime_iff_not_dvd]
    rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by
      intro hk0
      rw [hk0, mul_zero] at hk
      omega
    have hk1 : k ≠ 1 := by
      intro hk1
      rw [hk1, mul_one] at hk
      omega
    have hk2 : 2 ≤ k := by omega
    nlinarith
  have hunit : IsUnit (p : ZMod N) := (ZMod.isUnit_iff_coprime p N).mpr hcop
  have hmem : p ∈ reflectedRange N := mem_reflectedRange_iff.mpr ⟨hp1, hpN⟩
  have hchi0 : ∀ s : ℕ, (1 : DirichletCharacter ℂ N) (s : ZMod N) = 0 ∨
      (1 : DirichletCharacter ℂ N) (s : ZMod N) = 1 := by
    intro s
    by_cases hs : IsUnit (s : ZMod N)
    · exact Or.inr (MulChar.one_apply hs)
    · exact Or.inl (MulChar.map_nonunit _ hs)
  have hre : ∀ s : ℕ, (((1 : DirichletCharacter ℂ N) (s : ZMod N)).re : ℂ) =
      (1 : DirichletCharacter ℂ N) (s : ZMod N) := by
    intro s
    rcases hchi0 s with h | h <;> simp [h]
  have hP : Pchi N (1 : DirichletCharacter ℂ N) =
      (((∑ s ∈ reflectedRange N, ArithmeticFunction.vonMangoldt s *
        ((1 : DirichletCharacter ℂ N) (s : ZMod N)).re) : ℝ) : ℂ) := by
    unfold Pchi
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hre s]
  have hterm : ∀ s ∈ reflectedRange N, 0 ≤ ArithmeticFunction.vonMangoldt s *
      ((1 : DirichletCharacter ℂ N) (s : ZMod N)).re := by
    intro s _
    rcases hchi0 s with h | h <;> simp [h, ArithmeticFunction.vonMangoldt_nonneg]
  have hge : Real.log p ≤ ∑ s ∈ reflectedRange N, ArithmeticFunction.vonMangoldt s *
      ((1 : DirichletCharacter ℂ N) (s : ZMod N)).re := by
    have h1 := Finset.single_le_sum hterm hmem
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp, MulChar.one_apply hunit] at h1
    simpa using h1
  have hNle : N ≤ p * 2 := by omega
  have hlog : Real.log (N / 2 : ℝ) ≤ Real.log p :=
    Real.log_le_log (by positivity)
      ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by exact_mod_cast hNle))
  rw [hP, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg hterm)]
  exact le_trans hlog hge

/-- **The character format has no uniform threshold.** For the format `I = Chars(N) ⊕ {1}` of the
sign-normalized bridge (MA8 §1, MA10), with the direction leg `b(χ) = conj P_χ` bounded by the
house bound `e^H` and the cheap base locus containing the geometric grid of that house bound,
every copy number at which the assembler's conclusion holds exceeds `log₂ log(N/2)`. -/
theorem character_format_copy_gt_logb_log {N n : ℕ} (hN : 4 ≤ N) (hEven : Even N)
    {θ C H : ℝ} {Y : Option (DirichletCharacter ℂ N) → ℤ}
    {A B : Set (Option (DirichletCharacter ℂ N) → ℂ)}
    (hθ : 0 ≤ θ) (hB : B.Nonempty) (hH : 0 ≤ H)
    (hb : ∀ χ : DirichletCharacter ℂ N, ‖Pchi N χ‖ ≤ Real.exp H)
    (hA : ∀ x : Option (DirichletCharacter ℂ N) → ℕ,
      (∀ i, (2 : ℝ) ^ (x i) ≤ Real.exp H) → (fun i => ((2 : ℂ) ^ (x i))) ∈ A) :
    AssemblerHolds (Option (DirichletCharacter ℂ N)) n θ C Y A B →
      Real.logb 2 (Real.log (N / 2 : ℝ)) < n := by
  classical
  intro h
  have h1 : Real.logb 2 (Real.exp H) < n :=
    assembler_requires_copy_gt_logb_house (Option (DirichletCharacter ℂ N)) n hθ hB hH hA h
  have h2 : Real.log (N / 2 : ℝ) ≤ Real.exp H := le_trans (norm_Pchi_one_ge hN hEven) (hb 1)
  have hpos : 0 < Real.log (N / 2 : ℝ) :=
    Real.log_pos (by linarith [show (4 : ℝ) ≤ N by exact_mod_cast hN])
  have h3 : Real.logb 2 (Real.log (N / 2 : ℝ)) ≤ Real.logb 2 (Real.exp H) := by
    rw [Real.logb, Real.logb, Real.log_exp]
    have h4 : Real.log (Real.log (N / 2 : ℝ)) ≤ H := by
      have h5 := Real.log_le_log hpos h2
      rwa [Real.log_exp] at h5
    exact div_le_div_of_nonneg_right h4 (Real.log_nonneg (by norm_num))
  exact lt_of_le_of_lt h3 h1

end

#print axioms B1B1Port.MA11B.splitDot_zero_eq_form
#print axioms B1B1Port.MA11B.form_eq_zero_of_grid
#print axioms B1B1Port.MA11B.splitDot_zero_eq_zero_of_grid
#print axioms B1B1Port.MA11B.not_assemblerHolds_of_grid
#print axioms B1B1Port.MA11B.not_assemblerHolds_of_box
#print axioms B1B1Port.MA11B.not_assemblerHolds_of_geom_grid
#print axioms B1B1Port.MA11B.tensorSupply_geom_grid_le
#print axioms B1B1Port.MA11B.tensorSupply_box_le
#print axioms B1B1Port.MA11B.assembler_requires_copy_gt_logb_house
#print axioms B1B1Port.MA11B.no_uniform_threshold
#print axioms B1B1Port.MA11B.norm_Pchi_one_ge
#print axioms B1B1Port.MA11B.character_format_copy_gt_logb_log

end B1B1Port.MA11B
