import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerLocal
import ma10_bridge
import ma15_character_hvan

/-!
# MA16 — the assembler's actual probe and the sign-normalized bridge (`probe-compatibility`)

Checked against the **real** library definitions
(`OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPower` / `SplitPowerLocal`):

* `splitPower n j a b i = coeff_j ( ∏ k, (a (i k) + X * b (i k)) )`
* `splitDot f j a b = ∑ i, f i * splitPower n j a b i`
* `PairVanishes f θ a b : ∀ j, (j : ℝ) ≤ θ * n → splitDot f j a b = 0`

and against the port's own bridge file `ma10_bridge.lean` (`B1B1Port.MA10`):

* `unitTypeII N = T^×(N)`, the unit-restricted raw Type-II sum at the cutoff `cutU N`,
* `Σ_χ χ(-1)·D_χ·conj(P_χ) = φ(N)·T^×(N)` (`sum_chars_bridge`).

## What this file proves

The assembler's output (`Multiplicity.lift`, `Dual/Spec.lean`) is, for every sufficiently large
copy number `n`, a functional `f : (Fin n → I) → ℤ` with

* `|f i| ≤ 2^(10^6·B·h/g·n)`,
* `splitDot f 0 Y Y ≠ 0`,
* `PairVanishes f θ a' b'` for **every** atom pair `(a', b')` of prices `≤ w − g`, `≤ w + d`.

The node `probe-compatibility` (MA2 §5 · MA8.1) asks whether that functional can at the same time
carry the sign-normalized character bridge `splitDot f 1 a b = c·n(n−1)·φ(N)·T^×(N)`, `c ≠ 0`.

1. **`splitDot_one_sub_le`** (no hypothesis on the form of `f`): if `f` annihilates the degree-one
   split power at the cheap atom `a − e` in the cheap direction `b` — the `j = 1` instance of the
   assembler's own cheap-locus vanishing — then the bridge readout at `a` is bounded by the size
   of the perturbation alone,

   `‖splitDot f 1 a b − splitDot f 1 (a − e) b‖ ≤ n(n−1)·2^{n−2}·e^{n(D+F+H)−P}`.

   So the assembler's own output already gives the estimate with the **full** proximity exponent
   `P` as the gain; `norm_splitDot_step` applied to the assembler's actual output has `θ' = θ`
   and therefore no gain at all.

2. **`ma16_no_go_20`**: at `N = 20`, for every `n ≥ 2`, there is **no** functional `f`, no data
   `a, b, e` and no size/proximity/gain package with `PairVanishes f θ (a − e) b`, `1 ≤ θ·n`,
   `n(D+F+4+H) ≤ P`, and `splitDot f 1 a b = c·n(n−1)·φ(20)·T^×(20)` with `c ≠ 0`. The
   obstruction is the arithmetic certificate `unitTypeII_20_lt : T^×(20) < −2` (a single
   negative term, `T^×(20) = −log 3·log 11`).

3. **`character_vanishing_readout`**: in the format-prescribed reading of the bridge (MA15 §2
   rigidity: the probe is the sign probe plus an invisible `w`-term), the assembler's own
   vanishing at the single cheap pair `(a − e, b)` — no perturbation family — already forces the
   readout identity `splitDot f 1 a b = n(n−1)·Σ_χ σ(χ)·ε(χ)·B(χ)`.

4. **`character_vanishing_same_legs`**: if the bridge's own legs are the cheap pair, the
   assembler's vanishing forces `Σ_χ σ(χ)·A(χ)·B(χ) = 0`.

Check with (from the repository root):

```text
lake env lean -R . -o /tmp/opencode/ma16/ma15_character_hvan.olean ma15_character_hvan.lean
LEAN_PATH=/tmp/opencode/ma16:$LEAN_PATH lake env lean ma16_probe_compatibility.lean
```
-/

open OAI.NumberTheory.Transcendence.Tensor.Dual
open Finset
open B1B1Port.MA10
open B1B1Port.ATGTypeII

namespace MA16ProbeCompatibility

/-! ## 1. A telescoping bound for a difference of products -/

section Telescoping

variable {K : Type*} [NormedField K]

lemma prod_norm_le_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → K) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ j ∈ s, ‖x j‖ ≤ M) : ∏ j ∈ s, ‖x j‖ ≤ M ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [prod_insert hat, card_insert_of_notMem hat, pow_succ']
    exact mul_le_mul (hx a (mem_insert_self a t))
      (ih fun j hj => hx j (mem_insert_of_mem hj))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM

lemma norm_prod_le_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → K) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ j ∈ s, ‖x j‖ ≤ M) : ‖∏ j ∈ s, x j‖ ≤ M ^ s.card := by
  rw [norm_prod]
  exact prod_norm_le_pow s x M hM hx

/-- A difference of two products over the same finset, with both factors bounded by `M`, is
bounded by `Σ_j ‖x j − y j‖ · M^{|s|−1}`. -/
lemma norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x y : ι → K) (M : ℝ)
    (hM : 0 ≤ M) (hx : ∀ j ∈ s, ‖x j‖ ≤ M) (hy : ∀ j ∈ s, ‖y j‖ ≤ M) :
    ‖∏ j ∈ s, x j - ∏ j ∈ s, y j‖ ≤ ∑ j ∈ s, ‖x j - y j‖ * M ^ (s.card - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hx' : ∀ j ∈ t, ‖x j‖ ≤ M := fun j hj => hx j (mem_insert_of_mem hj)
    have hy' : ∀ j ∈ t, ‖y j‖ ≤ M := fun j hj => hy j (mem_insert_of_mem hj)
    have hya : ‖y a‖ ≤ M := hy a (mem_insert_self a t)
    rw [prod_insert hat, prod_insert hat, sum_insert hat, card_insert_of_notMem hat]
    have hsplit : x a * ∏ j ∈ t, x j - y a * ∏ j ∈ t, y j =
        (x a - y a) * ∏ j ∈ t, x j + y a * (∏ j ∈ t, x j - ∏ j ∈ t, y j) := by ring
    rw [hsplit]
    have hX : ‖∏ j ∈ t, x j‖ ≤ M ^ t.card := norm_prod_le_pow t x M hM hx'
    have hT : ‖∏ j ∈ t, x j - ∏ j ∈ t, y j‖ ≤ ∑ j ∈ t, ‖x j - y j‖ * M ^ (t.card - 1) :=
      ih hx' hy'
    have h1 : ‖(x a - y a) * ∏ j ∈ t, x j + y a * (∏ j ∈ t, x j - ∏ j ∈ t, y j)‖ ≤
        ‖x a - y a‖ * M ^ t.card + M * ∑ j ∈ t, ‖x j - y j‖ * M ^ (t.card - 1) := by
      have htri := norm_add_le ((x a - y a) * ∏ j ∈ t, x j)
        (y a * (∏ j ∈ t, x j - ∏ j ∈ t, y j))
      have hA : ‖(x a - y a) * ∏ j ∈ t, x j‖ ≤ ‖x a - y a‖ * M ^ t.card := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hX (norm_nonneg _)
      have hB : ‖y a * (∏ j ∈ t, x j - ∏ j ∈ t, y j)‖ ≤
          M * ∑ j ∈ t, ‖x j - y j‖ * M ^ (t.card - 1) := by
        rw [norm_mul]; exact mul_le_mul hya hT (norm_nonneg _) hM
      linarith
    have h2 : M * ∑ j ∈ t, ‖x j - y j‖ * M ^ (t.card - 1) =
        ∑ j ∈ t, ‖x j - y j‖ * M ^ t.card := by
      rcases hk : t.card with _ | k
      · have ht : t = ∅ := Finset.card_eq_zero.mp hk
        simp [ht]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    simp only [Nat.add_sub_cancel]
    linarith

end Telescoping

/-! ## 2. The degree-one split power at `a` and at the cheap atom `a − e` -/

section SplitPower

/-- `splitPower n 1 a b i = Σ_k b(i_k)·∏_{k' ≠ k} a(i_{k'})`. -/
lemma splitPower_one_eq_sum {R : Type*} [CommRing R] {I : Type*} [DecidableEq I] {n : ℕ}
    (a b : I → R) (i : Fin n → I) :
    splitPower n 1 a b i = ∑ k : Fin n, b (i k) * ∏ k' ∈ univ.erase k, a (i k') := by
  rw [splitPower_sum, Finset.powersetCard_one, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.sdiff_singleton_eq_erase]

/-- The degree-one split power at `a` minus the degree-one split power at the cheap atom
`a − e`, for a single word `i`, is bounded by `n(n−1)·e^{H−P}·(2e^H)^{n−2}` under
`‖a‖, ‖b‖ ≤ e^H`, `‖e‖ ≤ e^{H−P}` and `0 ≤ P`. -/
lemma norm_splitPower_one_sub_le {K : Type*} [NormedField K] {I : Type*} [DecidableEq I]
    {n : ℕ} (a b e : I → K) (i : Fin n → I) {H P : ℝ} (hP : 0 ≤ P)
    (ha : ∀ j, ‖a j‖ ≤ Real.exp H) (hb : ∀ j, ‖b j‖ ≤ Real.exp H)
    (he : ∀ j, ‖e j‖ ≤ Real.exp (H - P)) :
    ‖splitPower n 1 a b i - splitPower n 1 (a - e) b i‖ ≤
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.exp H * Real.exp (H - P) *
        (2 * Real.exp H) ^ (n - 2) := by
  have hM : 0 ≤ 2 * Real.exp H := by positivity
  have hsub : ∀ j, ‖(a - e) j‖ ≤ 2 * Real.exp H := by
    intro j
    have h1 : ‖(a - e) j‖ ≤ ‖a j‖ + ‖e j‖ := norm_sub_le (a j) (e j)
    have h2 : Real.exp (H - P) ≤ Real.exp H := Real.exp_le_exp.mpr (by linarith)
    linarith [ha j, he j]
  have hterm : ∀ k : Fin n,
      ‖b (i k) * ∏ k' ∈ univ.erase k, a (i k') - b (i k) * ∏ k' ∈ univ.erase k, (a - e) (i k')‖ ≤
        Real.exp H * (((n - 1 : ℕ) : ℝ) * Real.exp (H - P) * (2 * Real.exp H) ^ (n - 2)) := by
    intro k
    have hfac : b (i k) * ∏ k' ∈ univ.erase k, a (i k') -
        b (i k) * ∏ k' ∈ univ.erase k, (a - e) (i k') =
        b (i k) * (∏ k' ∈ univ.erase k, a (i k') - ∏ k' ∈ univ.erase k, (a - e) (i k')) := by ring
    rw [hfac, norm_mul]
    have hx : ∀ j ∈ univ.erase k, ‖a (i j)‖ ≤ 2 * Real.exp H := fun j _ =>
      (ha (i j)).trans (by linarith [Real.exp_pos H])
    have hy : ∀ j ∈ univ.erase k, ‖(a - e) (i j)‖ ≤ 2 * Real.exp H := fun j _ => hsub (i j)
    have hprod := norm_prod_sub_prod_le (univ.erase k) (fun j => a (i j)) (fun j => (a - e) (i j))
      (2 * Real.exp H) hM hx hy
    have hcard : (univ.erase k).card = n - 1 := by simp
    have hdiff : ∀ j ∈ univ.erase k, ‖a (i j) - (a - e) (i j)‖ ≤ Real.exp (H - P) := by
      intro j _
      have h1 : a (i j) - (a - e) (i j) = e (i j) := by simp
      rw [h1]
      exact he (i j)
    have hsum : ∑ j ∈ univ.erase k,
          ‖a (i j) - (a - e) (i j)‖ * (2 * Real.exp H) ^ ((univ.erase k).card - 1) ≤
        ((n - 1 : ℕ) : ℝ) * Real.exp (H - P) * (2 * Real.exp H) ^ (n - 2) := by
      calc ∑ j ∈ univ.erase k,
            ‖a (i j) - (a - e) (i j)‖ * (2 * Real.exp H) ^ ((univ.erase k).card - 1)
          ≤ ∑ _j ∈ univ.erase k, Real.exp (H - P) * (2 * Real.exp H) ^ (n - 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hpe : (2 * Real.exp H) ^ ((univ.erase k).card - 1) =
                (2 * Real.exp H) ^ (n - 2) := by rw [hcard]; rfl
            rw [hpe]
            exact mul_le_mul_of_nonneg_right (hdiff j hj) (by positivity)
        _ = ((univ.erase k).card : ℝ) * (Real.exp (H - P) * (2 * Real.exp H) ^ (n - 2)) := by simp
        _ = ((n - 1 : ℕ) : ℝ) * Real.exp (H - P) * (2 * Real.exp H) ^ (n - 2) := by
            rw [hcard]; ring
    calc ‖b (i k)‖ * ‖∏ k' ∈ univ.erase k, a (i k') - ∏ k' ∈ univ.erase k, (a - e) (i k')‖
        ≤ Real.exp H * ∑ j ∈ univ.erase k,
            ‖a (i j) - (a - e) (i j)‖ * (2 * Real.exp H) ^ ((univ.erase k).card - 1) :=
          mul_le_mul (hb (i k)) hprod (norm_nonneg _) (by positivity)
      _ ≤ Real.exp H * (((n - 1 : ℕ) : ℝ) * Real.exp (H - P) * (2 * Real.exp H) ^ (n - 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  rw [splitPower_one_eq_sum, splitPower_one_eq_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ k : Fin n, (b (i k) * ∏ k' ∈ univ.erase k, a (i k') -
          b (i k) * ∏ k' ∈ univ.erase k, (a - e) (i k'))‖
      ≤ ∑ k : Fin n, ‖b (i k) * ∏ k' ∈ univ.erase k, a (i k') -
          b (i k) * ∏ k' ∈ univ.erase k, (a - e) (i k')‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, Real.exp H * (((n - 1 : ℕ) : ℝ) * Real.exp (H - P) *
          (2 * Real.exp H) ^ (n - 2)) := Finset.sum_le_sum fun k _ => hterm k
    _ = (n : ℝ) * (Real.exp H * (((n - 1 : ℕ) : ℝ) * Real.exp (H - P) *
          (2 * Real.exp H) ^ (n - 2))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.exp H * Real.exp (H - P) *
          (2 * Real.exp H) ^ (n - 2) := by ring

end SplitPower

/-! ## 3. The sharp consequence of the assembler's own cheap-locus vanishing -/

section Estimate

/-- Auxiliary form, valid for every `n`. -/
theorem splitDot_one_sub_le_aux {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (f : (Fin n → I) → ℤ) (a b e : I → ℂ) {D F H P : ℝ} (hP : 0 ≤ P)
    (hD : (Fintype.card I : ℝ) ≤ Real.exp D) (hf : ∀ i, |(f i : ℝ)| ≤ Real.exp (F * n))
    (ha : ∀ i, ‖a i‖ ≤ Real.exp H) (hb : ∀ i, ‖b i‖ ≤ Real.exp H)
    (he : ∀ i, ‖e i‖ ≤ Real.exp (H - P)) :
    ‖splitDot f 1 a b - splitDot f 1 (a - e) b‖ ≤
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.exp ((n : ℝ) * D) * Real.exp (F * n) *
        Real.exp H * Real.exp (H - P) * (2 * Real.exp H) ^ (n - 2) := by
  rw [splitDot_sum, splitDot_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin n → I,
      ‖(f i : ℂ) * splitPower n 1 a b i - (f i : ℂ) * splitPower n 1 (a - e) b i‖ ≤
        Real.exp (F * n) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.exp H * Real.exp (H - P) *
          (2 * Real.exp H) ^ (n - 2)) := by
    intro i
    rw [← mul_sub, norm_mul, Complex.norm_intCast]
    exact mul_le_mul (hf i)
      (norm_splitPower_one_sub_le a b e i hP ha hb he) (norm_nonneg _) (by positivity)
  have hcard : (Fintype.card (Fin n → I) : ℝ) ≤ Real.exp ((n : ℝ) * D) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hD n
  calc ‖∑ i : Fin n → I, ((f i : ℂ) * splitPower n 1 a b i -
          (f i : ℂ) * splitPower n 1 (a - e) b i)‖
      ≤ ∑ i : Fin n → I, ‖(f i : ℂ) * splitPower n 1 a b i -
          (f i : ℂ) * splitPower n 1 (a - e) b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n → I, Real.exp (F * n) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.exp H *
          Real.exp (H - P) * (2 * Real.exp H) ^ (n - 2)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (Fintype.card (Fin n → I) : ℝ) * (Real.exp (F * n) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) *
          Real.exp H * Real.exp (H - P) * (2 * Real.exp H) ^ (n - 2))) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ Real.exp ((n : ℝ) * D) * (Real.exp (F * n) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) *
          Real.exp H * Real.exp (H - P) * (2 * Real.exp H) ^ (n - 2))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.exp ((n : ℝ) * D) * Real.exp (F * n) *
          Real.exp H * Real.exp (H - P) * (2 * Real.exp H) ^ (n - 2) := by ring

/-- **The assembler's vanishing at the cheap pair bounds the readout.** Let `f` be any integral
functional (no hypothesis on its form), and let `a`, `b`, `e` satisfy the size package of
`norm_splitDot_step` (`card I ≤ e^D`, `|f i| ≤ e^{F·n}`, `‖a i‖, ‖b i‖ ≤ e^H`,
`‖e i‖ ≤ e^{H−P}`, `0 ≤ P`). Then, for `2 ≤ n`,

`‖splitDot f 1 a b − splitDot f 1 (a − e) b‖ ≤ n(n−1)·2^{n−2}·e^{n(D+F+H)−P}`.

The left-hand side is the bridge readout at the true legs minus the readout at the cheap pair
`(a − e, b)`; the latter is `0` for the assembler's probe when `1 ≤ θ·n`. The bound is the
elementary expansion at the cheap atom: no `hvan` family, no hypothesis on the form of `f`, and
no use of `norm_splitDot_step`. -/
theorem splitDot_one_sub_le {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → I) → ℤ) (a b e : I → ℂ) {D F H P : ℝ} (hP : 0 ≤ P)
    (hD : (Fintype.card I : ℝ) ≤ Real.exp D) (hf : ∀ i, |(f i : ℝ)| ≤ Real.exp (F * n))
    (ha : ∀ i, ‖a i‖ ≤ Real.exp H) (hb : ∀ i, ‖b i‖ ≤ Real.exp H)
    (he : ∀ i, ‖e i‖ ≤ Real.exp (H - P)) :
    ‖splitDot f 1 a b - splitDot f 1 (a - e) b‖ ≤
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * 2 ^ (n - 2) * Real.exp ((n : ℝ) * (D + F + H) - P) := by
  refine (splitDot_one_sub_le_aux f a b e hP hD hf ha hb he).trans ?_
  have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn
  have hexp : Real.exp ((n : ℝ) * D) * Real.exp (F * n) * Real.exp H * Real.exp (H - P) *
      Real.exp (((n - 2 : ℕ) : ℝ) * H) = Real.exp ((n : ℝ) * (D + F + H) - P) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [h2]; ring
  have hrew : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.exp ((n : ℝ) * D) * Real.exp (F * n) *
      Real.exp H * Real.exp (H - P) * (2 * Real.exp H) ^ (n - 2) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * 2 ^ (n - 2) *
        (Real.exp ((n : ℝ) * D) * Real.exp (F * n) * Real.exp H * Real.exp (H - P) *
          Real.exp (((n - 2 : ℕ) : ℝ) * H)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; ring
  rw [hrew, hexp]

/-- **The bridge value is bounded by the proximity.** If `f` annihilates the cheap pair
`(a − e, b)` — the assembler's own cheap-locus vanishing, `1 ≤ θ·n` — and carries the bridge
`splitDot f 1 a b = c·n(n−1)·φ(N)·T^×(N)` with `c ≠ 0`, then

`|T^×(N)| ≤ 2^{n−2}·e^{n(D+F+H)−P}/φ(N)`. -/
theorem unitTypeII_vanishing_bound {I : Type*} [Fintype I] [DecidableEq I] {N n : ℕ} (hN : 1 < N)
    (hn : 2 ≤ n) (f : (Fin n → I) → ℤ) (a b e : I → ℂ) {D F H P θ : ℝ} {c : ℤ} (hP : 0 ≤ P)
    (hD : (Fintype.card I : ℝ) ≤ Real.exp D) (hf : ∀ i, |(f i : ℝ)| ≤ Real.exp (F * n))
    (ha : ∀ i, ‖a i‖ ≤ Real.exp H) (hb : ∀ i, ‖b i‖ ≤ Real.exp H)
    (he : ∀ i, ‖e i‖ ≤ Real.exp (H - P))
    (hvan : PairVanishes f θ (a - e) b) (hθ : 1 ≤ θ * (n : ℝ)) (hc : c ≠ 0)
    (hbridge : splitDot f 1 a b = (c : ℂ) * ((n * (n - 1) : ℕ) : ℂ) * (N.totient : ℂ) *
      (unitTypeII N : ℂ)) :
    |unitTypeII N| ≤ 2 ^ (n - 2) * Real.exp ((n : ℝ) * (D + F + H) - P) / (N.totient : ℝ) := by
  have h0 : splitDot f 1 (a - e) b = 0 := hvan 1 (by exact_mod_cast hθ)
  have hest := splitDot_one_sub_le hn f a b e hP hD hf ha hb he
  rw [h0, sub_zero, hbridge] at hest
  have hnorm : ‖(c : ℂ) * ((n * (n - 1) : ℕ) : ℂ) * (N.totient : ℂ) * (unitTypeII N : ℂ)‖ =
      |(c : ℝ)| * ((n * (n - 1) : ℕ) : ℝ) * (N.totient : ℝ) * |unitTypeII N| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_natCast,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm] at hest
  have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at hest
  have hnn : (0 : ℝ) < (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    have hn0 : 0 < n := by omega
    have hn1 : 0 < n - 1 := by omega
    have h : (0 : ℝ) < ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn0 hn1
    rwa [hcast] at h
  have hφ0 : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast (Nat.totient_pos).mpr (by omega)
  have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  have hdiv : |(c : ℝ)| * (N.totient : ℝ) * |unitTypeII N| ≤
      2 ^ (n - 2) * Real.exp ((n : ℝ) * (D + F + H) - P) := by
    have hest' : ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * (|(c : ℝ)| * (N.totient : ℝ) * |unitTypeII N|) ≤
        ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * (2 ^ (n - 2) *
          Real.exp ((n : ℝ) * (D + F + H) - P)) := by linear_combination hest
    exact le_of_mul_le_mul_left hest' hnn
  have hpt : |unitTypeII N| * (N.totient : ℝ) ≤ |(c : ℝ)| * (N.totient : ℝ) * |unitTypeII N| := by
    have h1 : |unitTypeII N| * (N.totient : ℝ) * 1 ≤
        |unitTypeII N| * (N.totient : ℝ) * |(c : ℝ)| :=
      mul_le_mul_of_nonneg_left hc1 (mul_nonneg (abs_nonneg _) hφ0.le)
    calc |unitTypeII N| * (N.totient : ℝ)
        = |unitTypeII N| * (N.totient : ℝ) * 1 := by ring
      _ ≤ |unitTypeII N| * (N.totient : ℝ) * |(c : ℝ)| := h1
      _ = |(c : ℝ)| * (N.totient : ℝ) * |unitTypeII N| := by ring
  exact (le_div_iff₀ hφ0).mpr (hpt.trans hdiv)

/-- **The framework's gain budget makes the bound tiny.** With `n(D+F+4+H) ≤ P` — the
`PairVanishes.far` gain condition `D+F+4+H < θ·P` at the rate `θ = 1/n`, which the assembler's
rate condition `2dθ + 400√θ ≤ g/2` allows for large `n` — the bound of
`unitTypeII_vanishing_bound` gives `|T^×(N)| ≤ e^{−8}/φ(N)` for every `n ≥ 2`. -/
theorem unitTypeII_vanishing_bound_gain {I : Type*} [Fintype I] [DecidableEq I] {N n : ℕ}
    (hN : 1 < N) (hn : 2 ≤ n) (f : (Fin n → I) → ℤ) (a b e : I → ℂ) {D F H P θ : ℝ} {c : ℤ}
    (hP : 0 ≤ P)
    (hgain : (n : ℝ) * (D + F + 4 + H) ≤ P)
    (hD : (Fintype.card I : ℝ) ≤ Real.exp D) (hf : ∀ i, |(f i : ℝ)| ≤ Real.exp (F * n))
    (ha : ∀ i, ‖a i‖ ≤ Real.exp H) (hb : ∀ i, ‖b i‖ ≤ Real.exp H)
    (he : ∀ i, ‖e i‖ ≤ Real.exp (H - P))
    (hvan : PairVanishes f θ (a - e) b) (hθ : 1 ≤ θ * (n : ℝ)) (hc : c ≠ 0)
    (hbridge : splitDot f 1 a b = (c : ℂ) * ((n * (n - 1) : ℕ) : ℂ) * (N.totient : ℂ) *
      (unitTypeII N : ℂ)) :
    |unitTypeII N| ≤ Real.exp (-8) / (N.totient : ℝ) := by
  have h := unitTypeII_vanishing_bound hN hn f a b e hP hD hf ha hb he hvan hθ hc hbridge
  refine h.trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hexp : Real.exp ((n : ℝ) * (D + F + H) - P) ≤ Real.exp (-4 * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : 2 ^ (n - 2) * Real.exp (-4 * (n : ℝ)) ≤ Real.exp (-8) := by
    have hx : 2 ^ (n - 2) * Real.exp (-4 * (n : ℝ)) = (2 * Real.exp (-4)) ^ n / 4 := by
      have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn
      have h1 : (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ ((n - 2 : ℕ) : ℝ) := (Real.rpow_natCast 2 (n - 2)).symm
      rw [h1, hn2, Real.rpow_sub (by norm_num), Real.rpow_two, Real.rpow_natCast, mul_pow,
        ← Real.exp_nat_mul]
      have h3 : (n : ℝ) * (-4) = -4 * (n : ℝ) := by ring
      rw [h3]
      ring
    rw [hx]
    have hbase : 2 * Real.exp (-4) ≤ 1 := by
      have h2le : (2 : ℝ) ≤ Real.exp 4 := by
        have := Real.add_one_le_exp 4
        linarith
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 4)]
      exact h2le
    have hpow : (2 * Real.exp (-4)) ^ n ≤ (2 * Real.exp (-4)) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) hbase hn
    have hsq : (2 * Real.exp (-4)) ^ 2 = 4 * Real.exp (-8) := by
      calc (2 * Real.exp (-4)) ^ 2 = 4 * (Real.exp (-4) * Real.exp (-4)) := by ring
        _ = 4 * Real.exp (-8) := by rw [← Real.exp_add]; norm_num
    linarith
  calc 2 ^ (n - 2) * Real.exp ((n : ℝ) * (D + F + H) - P)
      ≤ 2 ^ (n - 2) * Real.exp (-4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ Real.exp (-8) := h2

end Estimate

/-! ## 4. The arithmetic certificate at `N = 20` -/

section Arithmetic

lemma cutU_20 : cutU 20 = 1 := by
  unfold cutU
  have hlt : ((20 : ℕ) : ℝ) ^ (1 / 5 : ℝ) < 2 := by
    calc ((20 : ℕ) : ℝ) ^ (1 / 5 : ℝ) < (32 : ℝ) ^ (1 / 5 : ℝ) :=
          Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by norm_num
      _ = (2 : ℝ) ^ (((5 : ℕ) : ℝ) * (1 / 5 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = 2 := by norm_num
  apply (Nat.floor_eq_iff (Real.rpow_nonneg (by norm_num) _)).mpr
  constructor
  · exact Real.one_le_rpow (by norm_num) (by norm_num)
  · convert hlt using 1
    norm_num

lemma truncatedMoebius_one_three : truncatedMoebius 1 3 = -1 := by
  unfold truncatedMoebius
  rw [show (3 : ℕ).divisors.filter (fun d => 1 < d) = {3} by decide]
  simp [ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 3)]

/-- `T^×(20) = −log 3·log 11`: the only admissible Type-II pair with a unit reflected prime
power is `(3, 3)`. -/
theorem unitTypeII_20 : unitTypeII 20 = -(Real.log 3 * Real.log 11) := by
  unfold unitTypeII
  rw [cutU_20]
  unfold unitTypeIIAt
  have hset : typeIIPairs 1 20 = {(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (4, 2)} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have h22 : (20 : ℕ) - 2 * 2 = 16 := by norm_num
  have h23 : (20 : ℕ) - 2 * 3 = 14 := by norm_num
  have h24 : (20 : ℕ) - 2 * 4 = 12 := by norm_num
  have h32 : (20 : ℕ) - 3 * 2 = 14 := by norm_num
  have h33 : (20 : ℕ) - 3 * 3 = 11 := by norm_num
  have h42 : (20 : ℕ) - 4 * 2 = 12 := by norm_num
  rw [h22, h23, h24, h32, h33, h42,
    ite_eq_right (by decide : ¬ Nat.Coprime 16 20), ite_eq_right (by decide : ¬ Nat.Coprime 14 20),
    ite_eq_right (by decide : ¬ Nat.Coprime 12 20), ite_eq_right (by decide : ¬ Nat.Coprime 14 20),
    ite_eq_left (by decide : Nat.Coprime 11 20), ite_eq_right (by decide : ¬ Nat.Coprime 12 20),
    truncatedMoebius_one_three,
    ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 3),
    ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 11)]
  push_cast
  ring

/-- `T^×(20) < −2`, since `log 3 > 1` and `log 11 > 2`. -/
theorem unitTypeII_20_lt : unitTypeII 20 < -2 := by
  rw [unitTypeII_20]
  have h3 : 1 < Real.log 3 := by
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have h11 : 2 < Real.log 11 := by
    have he : Real.exp 2 < 11 := by
      have h1 : Real.exp 1 < 3 := by
        have := Real.exp_one_lt_d9
        linarith
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ < 3 * 3 := mul_lt_mul'' h1 h1 (Real.exp_pos 1).le (Real.exp_pos 1).le
        _ < 11 := by norm_num
    have := Real.log_lt_log (Real.exp_pos 2) he
    rwa [Real.log_exp] at this
  have hmul : 1 * 2 < Real.log 3 * Real.log 11 :=
    mul_lt_mul'' h3 h11 (by norm_num) (by norm_num)
  linarith

end Arithmetic

/-! ## 5. The no-go at `N = 20` -/

section NoGo

/-- **MA16, packaged (the character-model no-go for `probe-compatibility`).** At `N = 20`, for
every copy number `n ≥ 2`, every finite format `I`, every functional `f`, every data
`a, b, e : I → ℂ` and every size/proximity/gain package, the following are incompatible:

* the size package of `norm_splitDot_step` (`card I ≤ e^D`, `|f i| ≤ e^{F·n}`,
  `‖a i‖, ‖b i‖ ≤ e^H`, `‖e i‖ ≤ e^{H−P}`, `0 ≤ P`);
* the gain budget `n(D+F+4+H) ≤ P`;
* the assembler's own cheap-locus vanishing `PairVanishes f θ (a − e) b` with `1 ≤ θ·n`;
* the bridge `splitDot f 1 a b = c·n(n−1)·φ(20)·T^×(20)` with `c ≠ 0`.

So the assembler's actual probe cannot carry the sign-normalized bridge at `N = 20` in any
package in which the framework produces an estimate. -/
theorem ma16_no_go_20 {I : Type*} [Fintype I] [DecidableEq I] (n : ℕ) (hn : 2 ≤ n)
    (f : (Fin n → I) → ℤ) (a b e : I → ℂ) (D F H P θ : ℝ) (c : ℤ)
    (hD : (Fintype.card I : ℝ) ≤ Real.exp D) (hf : ∀ i, |(f i : ℝ)| ≤ Real.exp (F * n))
    (ha : ∀ i, ‖a i‖ ≤ Real.exp H) (hb : ∀ i, ‖b i‖ ≤ Real.exp H)
    (he : ∀ i, ‖e i‖ ≤ Real.exp (H - P)) (hP : 0 ≤ P)
    (hgain : (n : ℝ) * (D + F + 4 + H) ≤ P)
    (hvan : PairVanishes f θ (a - e) b) (hθ : 1 ≤ θ * (n : ℝ))
    (hbridge : splitDot f 1 a b = (c : ℂ) * ((n * (n - 1) : ℕ) : ℂ) * (Nat.totient 20 : ℂ) *
      (unitTypeII 20 : ℂ))
    (hc : c ≠ 0) : False := by
  have hbound := unitTypeII_vanishing_bound_gain (by norm_num : 1 < 20) hn f a b e hP hgain
    hD hf ha hb he hvan hθ hc hbridge
  have hφ : (Nat.totient 20 : ℝ) = 8 := by exact_mod_cast (by decide : Nat.totient 20 = 8)
  rw [hφ] at hbound
  have hlt : unitTypeII 20 < -2 := unitTypeII_20_lt
  have habs : 2 < |unitTypeII 20| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hsmall : Real.exp (-8) / 8 < 2 := by
    have h1 : Real.exp (-8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  linarith

/-- **The same-legs reading.** If the bridge's own legs are the cheap pair (the vanishing is
imposed at `(a, b)` itself), the assembler's vanishing and the bridge are incompatible at
`N = 20`. -/
theorem ma16_no_go_20_same_legs {I : Type*} [Fintype I] (n : ℕ) (hn : 2 ≤ n)
    (f : (Fin n → I) → ℤ) (a b : I → ℂ) (θ : ℝ) (c : ℤ)
    (hvan : PairVanishes f θ a b) (hθ : 1 ≤ θ * (n : ℝ))
    (hbridge : splitDot f 1 a b = (c : ℂ) * ((n * (n - 1) : ℕ) : ℂ) * (Nat.totient 20 : ℂ) *
      (unitTypeII 20 : ℂ))
    (hc : c ≠ 0) : False := by
  have h0 : splitDot f 1 a b = 0 := hvan 1 (by exact_mod_cast hθ)
  rw [h0] at hbridge
  have hc0 : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hφ0 : (Nat.totient 20 : ℂ) ≠ 0 := by
    exact_mod_cast (by decide : Nat.totient 20 ≠ 0)
  have hn0 : ((n * (n - 1) : ℕ) : ℂ) ≠ 0 := by
    have hn0' : n * (n - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact_mod_cast hn0'
  have hT0 : (unitTypeII 20 : ℂ) = 0 := by
    rcases mul_eq_zero.mp hbridge.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hc0
        · exact absurd h hn0
      · exact absurd h hφ0
    · exact h
  have hT : unitTypeII 20 = 0 := Complex.ofReal_injective hT0
  linarith [unitTypeII_20_lt]

end NoGo

/-! ## 6. The format-prescribed reading: the readout identity from the single cheap pair -/

section CharacterModel

open MA15CharacterHvan

variable {Chars : Type*} [Fintype Chars] {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- **The assembler's own vanishing at the single cheap pair gives the readout identity.** For the
sign probe of the character model (MA1 §5 / MA8 / MA9 / MA10, with the invisible `w`-term of
MA15 §2), if the assembler's cheap-locus vanishing holds at the cheap pair
`(a − e, b)` with `1 ≤ θ·n` and `e(u) ≠ 1`, then

`splitDot f 1 a b = n(n−1)·Σ_χ σ(χ)·ε(χ)·B(χ)`.

This is the `t = 0` instance of MA15's `character_hvan_readout`: the perturbation family is not
needed, the assembler's actual output suffices. -/
theorem character_vanishing_readout (σ : Chars → ℤ) (w : ℤ) (A B ε : Chars → K) (δ : K) {θ : ℝ}
    (hn : 2 ≤ n) (hδ : δ ≠ 1)
    (hvan : PairVanishes (signProbe σ w (n := n)) θ (charA A - charE ε δ) (charB B))
    (hθ1 : 1 ≤ θ * n) :
    splitDot (signProbe σ w (n := n)) 1 (charA A) (charB B) =
      ((n * (n - 1) : ℕ) : K) * ∑ χ : Chars, (σ χ : K) * ε χ * B χ := by
  have h1 : splitDot (signProbe σ w (n := n)) 1
      (charA (K := K) A - charE ε δ) (charB (K := K) B + (0 : K) • charE ε δ) = 0 := by
    simpa using hvan 1 (by exact_mod_cast hθ1)
  rw [family_coeff_one] at h1
  simp only [zero_mul, add_zero, mul_zero] at h1
  have hfac : (n.choose 2 : K) ≠ 0 := by
    have : n.choose 2 ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    exact Nat.cast_ne_zero.mpr this
  have hpow : (1 - δ) ^ (n - 2) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hδ))
  have hS2 : ∑ χ : Chars, (σ χ : K) * (2 * (A χ - ε χ) * B χ) = 0 := by
    have h1' : (n.choose 2 : K) * ((1 - δ) ^ (n - 2) *
        ∑ χ : Chars, (σ χ : K) * (2 * (A χ - ε χ) * B χ)) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp h1' with h | h
    · exact absurd h hfac
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hpow
      · exact h
  have hS : ∑ χ : Chars, (σ χ : K) * (A χ - ε χ) * B χ = 0 := by
    have h2 : 2 * ∑ χ : Chars, (σ χ : K) * (A χ - ε χ) * B χ = 0 := by
      have : 2 * ∑ χ : Chars, (σ χ : K) * (A χ - ε χ) * B χ =
          ∑ χ : Chars, (σ χ : K) * (2 * (A χ - ε χ) * B χ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun χ _ => by ring
      rw [this]
      exact hS2
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h two_ne_zero
    · exact h
  rw [bridge_signProbe]
  have hsplit : (∑ χ : Chars, (σ χ : K) * A χ * B χ) =
      (∑ χ : Chars, (σ χ : K) * ε χ * B χ) + ∑ χ : Chars, (σ χ : K) * (A χ - ε χ) * B χ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun χ _ => by ring
  rw [hsplit, hS, add_zero]

/-- **The same-legs reading in the character model.** If the bridge's own legs are the cheap
pair, the assembler's vanishing forces `Σ_χ σ(χ)·A(χ)·B(χ) = 0`. -/
theorem character_vanishing_same_legs (σ : Chars → ℤ) (w : ℤ) (A B : Chars → K) {θ : ℝ}
    (hn : 2 ≤ n)
    (hvan : PairVanishes (signProbe σ w (n := n)) θ (charA A) (charB B))
    (hθ1 : 1 ≤ θ * n) :
    ∑ χ : Chars, (σ χ : K) * A χ * B χ = 0 := by
  have h1 : splitDot (signProbe σ w (n := n)) 1 (charA (K := K) A) (charB (K := K) B) = 0 :=
    hvan 1 (by exact_mod_cast hθ1)
  rw [bridge_signProbe] at h1
  have hfac : ((n * (n - 1) : ℕ) : K) ≠ 0 := by
    have hn0 : n * (n - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact Nat.cast_ne_zero.mpr hn0
  exact (mul_eq_zero.mp h1).resolve_left hfac

end CharacterModel

end MA16ProbeCompatibility

#print axioms MA16ProbeCompatibility.splitDot_one_sub_le_aux
#print axioms MA16ProbeCompatibility.splitDot_one_sub_le
#print axioms MA16ProbeCompatibility.unitTypeII_vanishing_bound
#print axioms MA16ProbeCompatibility.unitTypeII_vanishing_bound_gain
#print axioms MA16ProbeCompatibility.unitTypeII_20
#print axioms MA16ProbeCompatibility.unitTypeII_20_lt
#print axioms MA16ProbeCompatibility.ma16_no_go_20
#print axioms MA16ProbeCompatibility.ma16_no_go_20_same_legs
#print axioms MA16ProbeCompatibility.character_vanishing_readout
#print axioms MA16ProbeCompatibility.character_vanishing_same_legs
