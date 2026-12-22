import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerLocal

/-!
# MA15 — the character-model full perturbation-family vanishing (`rank-one-hvan`)

Checked against the **real** library definitions
(`OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPower` / `SplitPowerLocal`):

* `splitPower n j a b i = coeff_j ( ∏ k, (a (i k) + X * b (i k)) )`
* `splitDot f j a b = ∑ i, f i * splitPower n j a b i`
* `PairVanishes f θ a b : ∀ j, (j : ℝ) ≤ θ * n → splitDot f j a b = 0`
* `norm_splitDot_step`'s vanishing hypothesis is
  `0 < P → ∀ t, PairVanishes f θ' (a - e) (b + t • e)`.

The scoped model is the character model of MA1 §5 / MA8 §1 / MA9 §1 / MA10:
`I = Chars ⊕ {u}`, `a(χ) = A χ`, `a(u) = 1`, `b(χ) = B χ`, `b(u) = 0`,
`e(χ) = ε χ`, `e(u) = δ`, and the prescribed probe `σ(χ)` on the `C(n,2)` tuples with
exactly two positions carrying `χ` and units elsewhere — here with an additional free
coefficient `w` on the constant tuple `(u,…,u)`, which the bridge does not see.
-/

open OAI.NumberTheory.Transcendence.Tensor.Dual
open Finset Polynomial

namespace MA15CharacterHvan

/-! ## 1. The character model -/

/-- The index type `I = Chars ⊕ {u}` of the character model. -/
abbrev Idx (Chars : Type*) := Chars ⊕ Unit

/-- `a(χ) = A χ`, `a(u) = 1`. -/
def charA {Chars K : Type*} [One K] (A : Chars → K) : Idx Chars → K
  | Sum.inl χ => A χ
  | Sum.inr _ => 1

/-- `b(χ) = B χ`, `b(u) = 0`. -/
def charB {Chars K : Type*} [Zero K] (B : Chars → K) : Idx Chars → K
  | Sum.inl χ => B χ
  | Sum.inr _ => 0

/-- `e(χ) = ε χ`, `e(u) = δ`. -/
def charE {Chars K : Type*} (ε : Chars → K) (δ : K) : Idx Chars → K
  | Sum.inl χ => ε χ
  | Sum.inr _ => δ

/-- The tuple with `χ` in the positions of `S` and the padding coordinate elsewhere. -/
def signPairTuple {Chars : Type*} {n : ℕ} (χ : Chars) (S : Finset (Fin n)) :
    Fin n → Idx Chars :=
  fun k => if k ∈ S then Sum.inl χ else Sum.inr ()

/-- The prescribed support of MA1 §5 / MA10: exactly two positions carry `χ`, the rest are
padding. -/
def IsSignPair {Chars : Type*} {n : ℕ} (χ : Chars) (i : Fin n → Idx Chars) : Prop :=
  ∃ S ∈ (univ : Finset (Fin n)).powersetCard 2, i = signPairTuple χ S

/-- The MA1 §5 / MA10 sign probe `σ(χ)` on the prescribed support, plus a free coefficient
`w` on the constant tuple. -/
noncomputable def signProbe {Chars : Type*} [Fintype Chars] (σ : Chars → ℤ) (w : ℤ)
    {n : ℕ} (i : Fin n → Idx Chars) : ℤ :=
  open Classical in
  (∑ χ : Chars, if IsSignPair χ i then σ χ else 0) + if i = (fun _ => Sum.inr ()) then w else 0

/-! ## 2. Polynomial helpers -/

section Helpers

variable {R : Type*} [CommRing R]

lemma coeff_mul_one (p q : R[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul]
  have h : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [h, Finset.sum_pair (by decide)]

lemma coeff_mul_two (p q : R[X]) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul]
  have h : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

lemma coeff_affine_zero (a b : R) : (C a + X * C b).coeff 0 = a := by
  rw [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]

lemma coeff_affine_one (a b : R) : (C a + X * C b).coeff 1 = b := by
  rw [coeff_add, coeff_C_succ, coeff_X_mul, coeff_C_zero, zero_add]

lemma coeff_affine_two (a b : R) : (C a + X * C b).coeff 2 = 0 := by
  rw [coeff_add, coeff_C_succ, coeff_X_mul, coeff_C_succ, add_zero]

lemma coeff_sq_affine_zero (a b : R) : ((C a + X * C b) ^ 2).coeff 0 = a ^ 2 := by
  rw [sq, mul_coeff_zero, coeff_affine_zero]; ring

lemma coeff_sq_affine_one (a b : R) : ((C a + X * C b) ^ 2).coeff 1 = 2 * a * b := by
  rw [sq, coeff_mul_one, coeff_affine_zero, coeff_affine_one]; ring

lemma coeff_sq_affine_two (a b : R) : ((C a + X * C b) ^ 2).coeff 2 = b ^ 2 := by
  rw [sq, coeff_mul_two, coeff_affine_zero, coeff_affine_one, coeff_affine_two]; ring

lemma coeff_pow_affine_zero (a b : R) (m : ℕ) : ((C a + X * C b) ^ m).coeff 0 = a ^ m := by
  rw [coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_C, eval_mul, eval_X, eval_C,
    zero_mul, add_zero]

lemma coeff_pow_affine_one (a b : R) : ∀ m : ℕ,
    ((C a + X * C b) ^ m).coeff 1 = (m : R) * a ^ (m - 1) * b
  | 0 => by simp [coeff_one]
  | 1 => by
    rw [pow_one, coeff_affine_one, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, one_mul]
  | m + 2 => by
    rw [pow_succ, coeff_mul_one, coeff_pow_affine_zero,
      coeff_pow_affine_one (a := a) (b := b) (m + 1), coeff_affine_zero, coeff_affine_one]
    simp only [Nat.add_sub_cancel]
    push_cast
    have h1 : (↑m + 1) * a ^ m * b * a = (↑m + 1) * (a ^ (m + 1) * b) := by
      rw [pow_succ]; ring
    rw [h1]
    ring

/-- A polynomial with a nonzero constant coefficient can be cancelled modulo `X^3`. -/
lemma coeff_eq_zero_of_mul_eq_zero {R : Type*} [CommRing R] [IsDomain R] {p q : R[X]}
    (hp : p.coeff 0 ≠ 0)
    (h0 : (p * q).coeff 0 = 0) (h1 : (p * q).coeff 1 = 0) (h2 : (p * q).coeff 2 = 0) :
    q.coeff 0 = 0 ∧ q.coeff 1 = 0 ∧ q.coeff 2 = 0 := by
  have hq0 : q.coeff 0 = 0 := by
    rw [mul_coeff_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hp
  have hq1 : q.coeff 1 = 0 := by
    rw [coeff_mul_one, hq0, mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hp
  have hq2 : q.coeff 2 = 0 := by
    rw [coeff_mul_two, hq0, hq1] at h2
    have h2' : p.coeff 0 * q.coeff 2 = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h2').resolve_left hp
  exact ⟨hq0, hq1, hq2⟩

lemma coeff_zero_form (a w : R) (L Q : R[X]) (m k : ℕ) :
    (C a * L ^ m * Q + C w * L ^ k).coeff 0 =
      a * (L ^ m).coeff 0 * Q.coeff 0 + w * (L ^ k).coeff 0 := by
  rw [coeff_add, mul_coeff_zero, mul_coeff_zero, mul_coeff_zero, coeff_C_zero, coeff_C_zero]

lemma coeff_one_form (a w : R) (L Q : R[X]) (m k : ℕ) :
    (C a * L ^ m * Q + C w * L ^ k).coeff 1 =
      a * (L ^ m).coeff 0 * Q.coeff 1 + a * (L ^ m).coeff 1 * Q.coeff 0
        + w * (L ^ k).coeff 1 := by
  rw [coeff_add, coeff_mul_one, mul_coeff_zero, coeff_C_zero, coeff_C_mul, coeff_C_mul]

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
  omega

end Helpers

/-! ## 3. The form of the sign probe -/

section Form

variable {Chars : Type*} [Fintype Chars] {R : Type*} [CommRing R] {n : ℕ}

omit [Fintype Chars] in
lemma signPairTuple_inj {χ : Chars} {S T : Finset (Fin n)}
    (h : signPairTuple χ S = signPairTuple χ T) : S = T := by
  ext k
  have hk := congrFun h k
  simp only [signPairTuple] at hk
  by_cases hS : k ∈ S <;> by_cases hT : k ∈ T
  · simp [hS, hT]
  · simp [hS, hT] at hk
  · simp [hS, hT] at hk
  · simp [hS, hT]

open Classical in
lemma sum_signPair (χ : Chars) (h : (Fin n → Idx Chars) → R) :
    ∑ i : Fin n → Idx Chars, (if IsSignPair χ i then h i else 0) =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, h (signPairTuple χ S) := by
  rw [← Finset.sum_filter]
  have himg : (univ : Finset (Fin n → Idx Chars)).filter (IsSignPair χ) =
      ((univ : Finset (Fin n)).powersetCard 2).image (signPairTuple χ) := by
    ext i
    simp [IsSignPair, Finset.mem_image, eq_comm]
  rw [himg, Finset.sum_image]
  intro S _ T _ hST
  exact signPairTuple_inj hST

omit [Fintype Chars] in
lemma prod_signPairTuple (χ : Chars) (g : Idx Chars → R) (S : Finset (Fin n))
    (hS : S ∈ (univ : Finset (Fin n)).powersetCard 2) :
    ∏ k : Fin n, g (signPairTuple χ S k) = g (Sum.inl χ) ^ 2 * g (Sum.inr ()) ^ (n - 2) := by
  have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
  have hsub : S ⊆ univ := (Finset.mem_powersetCard.mp hS).1
  simp only [signPairTuple]
  simp_rw [apply_ite g]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hfilt : (univ : Finset (Fin n)).filter (fun k => k ∈ S) = S := by
    ext k; simp
  have hcompl : (univ : Finset (Fin n)).filter (fun k => ¬ k ∈ S) = univ \ S := by
    ext k; simp
  rw [hfilt, hcompl]
  simp only [hcard, Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]

open Classical in
lemma sum_signProbe_support (σ : Chars → ℤ) (g : Idx Chars → R) :
    ∑ i : Fin n → Idx Chars,
        ((∑ χ : Chars, if IsSignPair χ i then σ χ else 0 : ℤ) : R) * ∏ k, g (i k) =
      (n.choose 2 : R) * (g (Sum.inr ())) ^ (n - 2) *
        ∑ χ : Chars, (σ χ : R) * (g (Sum.inl χ)) ^ 2 := by
  simp_rw [Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hχ : ∀ χ : Chars,
      (∑ i : Fin n → Idx Chars, ((if IsSignPair χ i then σ χ else 0 : ℤ) : R) * ∏ k, g (i k)) =
        (σ χ : R) * ((n.choose 2 : R) * (g (Sum.inl χ)) ^ 2 * (g (Sum.inr ())) ^ (n - 2)) := by
    intro χ
    have hit : ∀ x : Fin n → Idx Chars,
        ((if IsSignPair χ x then σ χ else 0 : ℤ) : R) * ∏ k, g (x k) =
          (σ χ : R) * (if IsSignPair χ x then ∏ k, g (x k) else 0) := by
      intro x
      by_cases hx : IsSignPair χ x <;> simp [hx]
    simp_rw [hit]
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    have himg : (univ : Finset (Fin n → Idx Chars)).filter (IsSignPair χ) =
        ((univ : Finset (Fin n)).powersetCard 2).image (signPairTuple χ) := by
      ext i
      simp [IsSignPair, Finset.mem_image, eq_comm]
    rw [himg, Finset.sum_image]
    · have hconst : ∀ S ∈ (univ : Finset (Fin n)).powersetCard 2,
          (∏ k, g (signPairTuple χ S k)) =
            (g (Sum.inl χ)) ^ 2 * (g (Sum.inr ())) ^ (n - 2) :=
        fun S hS => prod_signPairTuple χ g S hS
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · intro S _ T _ hST
      exact signPairTuple_inj hST
  simp_rw [hχ]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ => by ring

open Classical in
lemma sum_signProbe_const (w : ℤ) (g : Idx Chars → R) :
    ∑ i : Fin n → Idx Chars,
        ((if i = (fun _ : Fin n => Sum.inr ()) then w else 0 : ℤ) : R) * ∏ k, g (i k) =
      (w : R) * (g (Sum.inr ())) ^ n := by
  have hit : ∀ i : Fin n → Idx Chars,
      ((if i = (fun _ : Fin n => Sum.inr ()) then w else 0 : ℤ) : R) * ∏ k, g (i k) =
        if i = (fun _ : Fin n => Sum.inr ()) then (w : R) * ∏ k, g (i k) else 0 := by
    intro i
    by_cases hi : i = (fun _ : Fin n => Sum.inr ()) <;> simp [hi]
  simp_rw [hit]
  rw [Finset.sum_ite_eq']
  simp [Finset.prod_const, Finset.card_univ]

open Classical in
/-- **The form of the sign probe.** For every `a, b : Idx Chars → R`,

`splitDot (signProbe σ w) 0 (C ∘ a + X • (C ∘ b)) 0`
`  = C(n,2) · g(u)^(n−2) · ∑ χ, σ χ · g(χ)^2 + w · g(u)^n`

with `g i = C (a i) + X · C (b i)`. -/
theorem form_signProbe (σ : Chars → ℤ) (w : ℤ) (a b : Idx Chars → R) :
    splitDot (signProbe σ w (n := n)) 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0 =
      C (n.choose 2 : R) * (C (a (Sum.inr ())) + X * C (b (Sum.inr ()))) ^ (n - 2) *
          (∑ χ : Chars, C (σ χ : R) * (C (a (Sum.inl χ)) + X * C (b (Sum.inl χ))) ^ 2)
        + C (w : R) * (C (a (Sum.inr ())) + X * C (b (Sum.inr ()))) ^ n := by
  let g : Idx Chars → R[X] := fun j => C (a j) + X * C (b j)
  rw [splitDot_zero]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  have hprod : ∀ i : Fin n → Idx Chars,
      (∏ k : Fin n, (C (a (i k)) + X * C (b (i k)))) = ∏ k : Fin n, g (i k) :=
    fun _ => rfl
  simp_rw [hprod]
  have hsplit : (∑ i : Fin n → Idx Chars, (signProbe σ w i : R[X]) * ∏ k : Fin n, g (i k)) =
      (∑ i : Fin n → Idx Chars,
          ((∑ χ : Chars, if IsSignPair χ i then σ χ else 0 : ℤ) : R[X]) * ∏ k : Fin n, g (i k)) +
        (∑ i : Fin n → Idx Chars,
          ((if i = (fun _ : Fin n => Sum.inr ()) then w else 0 : ℤ) : R[X]) *
            ∏ k : Fin n, g (i k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [signProbe, Int.cast_add, Int.cast_sum, Int.cast_ite, Int.cast_zero]
    rw [add_mul, ite_mul, zero_mul]
  rw [hsplit]
  have hsup := sum_signProbe_support (n := n) σ g
  have hcon := sum_signProbe_const (n := n) w g
  rw [hsup, hcon]
  simp only [g, C_eq_natCast, C_eq_intCast]

end Form

/-! ## 4. The bridge -/

section Bridge

variable {Chars : Type*} [Fintype Chars] {K : Type*} [CommRing K] {n : ℕ}

/-- **The bridge identity** of MA10 for the sign probe, with the extra `w`-term. -/
theorem bridge_signProbe (σ : Chars → ℤ) (w : ℤ) (A B : Chars → K) :
    splitDot (signProbe σ w (n := n)) 1 (charA (K := K) A) (charB (K := K) B) =
      ((n * (n - 1) : ℕ) : K) * ∑ χ : Chars, (σ χ : K) * A χ * B χ := by
  rw [splitDot_eq_coeff, form_signProbe]
  have hu : C (charA A (Sum.inr ())) + X * C (charB B (Sum.inr ())) = 1 := by
    simp [charA, charB]
  have hχ : ∀ χ : Chars, C (charA A (Sum.inl χ)) + X * C (charB B (Sum.inl χ)) =
      C (A χ) + X * C (B χ) := fun χ => rfl
  simp_rw [hu, hχ]
  rw [one_pow, one_pow, mul_one, mul_one, coeff_add, coeff_C_mul, finsetSum_coeff,
    coeff_C_succ, add_zero]
  simp_rw [coeff_C_mul, coeff_sq_affine_one]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  have hcast : ((n * (n - 1) : ℕ) : K) = 2 * (n.choose 2 : K) := by
    have h := two_mul_choose_two n
    calc ((n * (n - 1) : ℕ) : K) = ((2 * n.choose 2 : ℕ) : K) := by rw [← h]
      _ = 2 * (n.choose 2 : K) := by push_cast; ring
  rw [hcast]
  ring

end Bridge

/-! ## 5. The perturbation family -/

section Family

variable {Chars : Type*} [Fintype Chars] {K : Type*} [CommRing K] {n : ℕ}

/-- The family polynomial: `splitDot f j (a − e) (b + t·e)` is the coefficient of `X^j` in the
form at the cheap base atom `a − e` and the tilted direction `b + t·e`. -/
theorem family_coeff (σ : Chars → ℤ) (w : ℤ) (A B ε : Chars → K) (δ t : K) (j : ℕ) :
    splitDot (signProbe σ w (n := n)) j
        (charA (K := K) A - charE ε δ) (charB (K := K) B + t • charE ε δ) =
      (C (n.choose 2 : K) * (C (1 - δ) + X * C (t * δ)) ^ (n - 2) *
          (∑ χ : Chars, C (σ χ : K) * (C (A χ - ε χ) + X * C (B χ + t * ε χ)) ^ 2)
        + C (w : K) * (C (1 - δ) + X * C (t * δ)) ^ n).coeff j := by
  rw [splitDot_eq_coeff, form_signProbe]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, charA, charB, charE,
    zero_add]

/-- `J₀(t)` in closed form. -/
theorem family_coeff_zero (σ : Chars → ℤ) (w : ℤ) (A B ε : Chars → K) (δ t : K) :
    splitDot (signProbe σ w (n := n)) 0
        (charA (K := K) A - charE ε δ) (charB (K := K) B + t • charE ε δ) =
      (n.choose 2 : K) * (1 - δ) ^ (n - 2) * (∑ χ : Chars, (σ χ : K) * (A χ - ε χ) ^ 2)
        + (w : K) * (1 - δ) ^ n := by
  rw [family_coeff, coeff_zero_form, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_pow_affine_zero]

/-- `J₁(t)` in closed form. -/
theorem family_coeff_one (σ : Chars → ℤ) (w : ℤ) (A B ε : Chars → K) (δ t : K) :
    splitDot (signProbe σ w (n := n)) 1
        (charA (K := K) A - charE ε δ) (charB (K := K) B + t • charE ε δ) =
      (n.choose 2 : K) *
          ((1 - δ) ^ (n - 2) * ∑ χ : Chars, (σ χ : K) * (2 * (A χ - ε χ) * (B χ + t * ε χ))
            + ((n - 2 : ℕ) : K) * (1 - δ) ^ (n - 3) * (t * δ) *
                ∑ χ : Chars, (σ χ : K) * (A χ - ε χ) ^ 2)
        + (w : K) * (n : K) * (1 - δ) ^ (n - 1) * (t * δ) := by
  rw [family_coeff, coeff_one_form, finsetSum_coeff, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_sq_affine_one, coeff_sq_affine_zero, coeff_pow_affine_zero,
    coeff_pow_affine_one]
  have hexp : n - 2 - 1 = n - 3 := by omega
  rw [hexp]
  ring

/-- The `X¹`-coefficient of the quadratic bracket `C(n,2) ∑ χ σ(χ) Y_χ² + w L²`. -/
theorem bracket_coeff_one (σ : Chars → ℤ) (w : ℤ) (A B ε : Chars → K) (δ t : K) :
    (C (n.choose 2 : K) *
        (∑ χ : Chars, C (σ χ : K) * (C (A χ - ε χ) + X * C (B χ + t * ε χ)) ^ 2) +
      C (w : K) * (C (1 - δ) + X * C (t * δ)) ^ 2).coeff 1 =
      (n.choose 2 : K) * ∑ χ : Chars, (σ χ : K) * (2 * (A χ - ε χ) * (B χ + t * ε χ))
        + (w : K) * (2 * (1 - δ) * (t * δ)) := by
  rw [coeff_add, coeff_C_mul, coeff_C_mul, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_sq_affine_one]

/-- The `X²`-coefficient of the quadratic bracket `C(n,2) ∑ χ σ(χ) Y_χ² + w L²`. -/
theorem bracket_coeff_two (σ : Chars → ℤ) (w : ℤ) (A B ε : Chars → K) (δ t : K) :
    (C (n.choose 2 : K) *
        (∑ χ : Chars, C (σ χ : K) * (C (A χ - ε χ) + X * C (B χ + t * ε χ)) ^ 2) +
      C (w : K) * (C (1 - δ) + X * C (t * δ)) ^ 2).coeff 2 =
      (n.choose 2 : K) * ∑ χ : Chars, (σ χ : K) * (B χ + t * ε χ) ^ 2
        + (w : K) * (t * δ) ^ 2 := by
  rw [coeff_add, coeff_C_mul, coeff_C_mul, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_sq_affine_two]

/-- The family polynomial factors as `L^(n−2) · (quadratic bracket)`. -/
theorem family_factor (σ : Chars → ℤ) (w : ℤ) (A B ε : Chars → K) (δ t : K) (j : ℕ)
    (hn : 2 ≤ n) :
    (C (n.choose 2 : K) * (C (1 - δ) + X * C (t * δ)) ^ (n - 2) *
        (∑ χ : Chars, C (σ χ : K) * (C (A χ - ε χ) + X * C (B χ + t * ε χ)) ^ 2) +
      C (w : K) * (C (1 - δ) + X * C (t * δ)) ^ n).coeff j =
    ((C (1 - δ) + X * C (t * δ)) ^ (n - 2) *
      (C (n.choose 2 : K) *
          (∑ χ : Chars, C (σ χ : K) * (C (A χ - ε χ) + X * C (B χ + t * ε χ)) ^ 2) +
        C (w : K) * (C (1 - δ) + X * C (t * δ)) ^ 2)).coeff j := by
  have hpow : (C (1 - δ) + X * C (t * δ)) ^ n =
      (C (1 - δ) + X * C (t * δ)) ^ (n - 2) * (C (1 - δ) + X * C (t * δ)) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have h : C (n.choose 2 : K) * (C (1 - δ) + X * C (t * δ)) ^ (n - 2) *
        (∑ χ : Chars, C (σ χ : K) * (C (A χ - ε χ) + X * C (B χ + t * ε χ)) ^ 2) +
      C (w : K) * (C (1 - δ) + X * C (t * δ)) ^ n =
      (C (1 - δ) + X * C (t * δ)) ^ (n - 2) *
        (C (n.choose 2 : K) *
            (∑ χ : Chars, C (σ χ : K) * (C (A χ - ε χ) + X * C (B χ + t * ε χ)) ^ 2) +
          C (w : K) * (C (1 - δ) + X * C (t * δ)) ^ 2) := by
    rw [hpow]; ring
  rw [h]

end Family

/-! ## 6. The no-go -/

section NoGo

variable {Chars : Type*} [Fintype Chars] {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- **R = 1: the readout is a linear form in the perturbation.** If the full perturbation
family of the sign probe vanishes at `θ'` with `1 ≤ θ'·n` and `e(u) ≠ 1`, then the bridge
readout equals `n(n−1) ∑ χ, σ χ · ε χ · B χ`. The hypothesis therefore already bounds the
readout by `n(n−1)·‖e‖·∑ χ |B χ|`, and `norm_splitDot_step` cannot improve on that. -/
theorem character_hvan_readout (σ : Chars → ℤ) (w : ℤ) (A B ε : Chars → K) (δ : K) {θ' : ℝ}
    (hn : 2 ≤ n) (hδ : δ ≠ 1)
    (hvan : ∀ t : K, PairVanishes (signProbe σ w (n := n)) θ'
      (charA (K := K) A - charE ε δ) (charB (K := K) B + t • charE ε δ))
    (hθ1 : 1 ≤ θ' * n) :
    splitDot (signProbe σ w (n := n)) 1 (charA (K := K) A) (charB (K := K) B) =
      ((n * (n - 1) : ℕ) : K) * ∑ χ : Chars, (σ χ : K) * ε χ * B χ := by
  have h1 : splitDot (signProbe σ w (n := n)) 1
      (charA (K := K) A - charE ε δ) (charB (K := K) B + (0 : K) • charE ε δ) = 0 :=
    hvan 0 1 (by exact_mod_cast hθ1)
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

/-- **R ≥ 2: the readout vanishes.** If the full perturbation family of the sign probe
vanishes at `θ'` with `2 ≤ θ'·n` and `e(u) ≠ 1`, then the bridge readout is `0`. -/
theorem character_hvan_readout_zero (σ : Chars → ℤ) (w : ℤ) (A B ε : Chars → K) (δ : K)
    {θ' : ℝ} (hn : 2 ≤ n) (hδ : δ ≠ 1)
    (hvan : ∀ t : K, PairVanishes (signProbe σ w (n := n)) θ'
      (charA (K := K) A - charE ε δ) (charB (K := K) B + t • charE ε δ))
    (hθ2 : 2 ≤ θ' * n) :
    splitDot (signProbe σ w (n := n)) 1 (charA (K := K) A) (charB (K := K) B) = 0 := by
  have hfac : (n.choose 2 : K) ≠ 0 := by
    have : n.choose 2 ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    exact Nat.cast_ne_zero.mpr this
  have hpow : (1 - δ) ^ (n - 2) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hδ))
  -- the bracket coefficients vanish at every t, by cancellation modulo X^3
  have hbr : ∀ t : K, ∀ j ≤ 2,
      (C (n.choose 2 : K) *
          (∑ χ : Chars, C (σ χ : K) * (C (A χ - ε χ) + X * C (B χ + t * ε χ)) ^ 2) +
        C (w : K) * (C (1 - δ) + X * C (t * δ)) ^ 2).coeff j = 0 := by
    intro t j hj
    have hvan_t : ∀ j' ≤ 2, splitDot (signProbe σ w (n := n)) j'
        (charA (K := K) A - charE ε δ) (charB (K := K) B + t • charE ε δ) = 0 := by
      intro j' hj'
      exact hvan t j' (by
        have : (j' : ℝ) ≤ 2 := by exact_mod_cast hj'
        exact this.trans hθ2)
    have h0 : ((C (1 - δ) + X * C (t * δ)) ^ (n - 2) *
        (C (n.choose 2 : K) *
            (∑ χ : Chars, C (σ χ : K) * (C (A χ - ε χ) + X * C (B χ + t * ε χ)) ^ 2) +
          C (w : K) * (C (1 - δ) + X * C (t * δ)) ^ 2)).coeff 0 = 0 := by
      rw [← family_factor σ w A B ε δ t 0 hn, ← family_coeff]
      exact hvan_t 0 (by omega)
    have h1 : ((C (1 - δ) + X * C (t * δ)) ^ (n - 2) *
        (C (n.choose 2 : K) *
            (∑ χ : Chars, C (σ χ : K) * (C (A χ - ε χ) + X * C (B χ + t * ε χ)) ^ 2) +
          C (w : K) * (C (1 - δ) + X * C (t * δ)) ^ 2)).coeff 1 = 0 := by
      rw [← family_factor σ w A B ε δ t 1 hn, ← family_coeff]
      exact hvan_t 1 (by omega)
    have h2 : ((C (1 - δ) + X * C (t * δ)) ^ (n - 2) *
        (C (n.choose 2 : K) *
            (∑ χ : Chars, C (σ χ : K) * (C (A χ - ε χ) + X * C (B χ + t * ε χ)) ^ 2) +
          C (w : K) * (C (1 - δ) + X * C (t * δ)) ^ 2)).coeff 2 = 0 := by
      rw [← family_factor σ w A B ε δ t 2 hn, ← family_coeff]
      exact hvan_t 2 (by omega)
    have hunit : ((C (1 - δ) + X * C (t * δ)) ^ (n - 2)).coeff 0 ≠ 0 := by
      rw [coeff_pow_affine_zero]
      exact hpow
    obtain ⟨_, hq1, hq2⟩ := coeff_eq_zero_of_mul_eq_zero hunit h0 h1 h2
    have hq0 : (C (n.choose 2 : K) *
          (∑ χ : Chars, C (σ χ : K) * (C (A χ - ε χ) + X * C (B χ + t * ε χ)) ^ 2) +
        C (w : K) * (C (1 - δ) + X * C (t * δ)) ^ 2).coeff 0 = 0 := by
      rw [mul_coeff_zero, coeff_pow_affine_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left hpow
    interval_cases j
    · exact hq0
    · exact hq1
    · exact hq2
  -- the two mixed sums vanish
  have hB : ∑ χ : Chars, (σ χ : K) * (A χ - ε χ) * B χ = 0 := by
    have hq1 := hbr 0 1 (by omega)
    rw [bracket_coeff_one] at hq1
    simp only [zero_mul, add_zero, mul_zero] at hq1
    have h1' : (n.choose 2 : K) * (2 * ∑ χ : Chars, (σ χ : K) * (A χ - ε χ) * B χ) = 0 := by
      have : (n.choose 2 : K) * ∑ χ : Chars, (σ χ : K) * (2 * (A χ - ε χ) * B χ) =
          (n.choose 2 : K) * (2 * ∑ χ : Chars, (σ χ : K) * (A χ - ε χ) * B χ) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun χ _ => by ring
      rw [← this]
      exact hq1
    rcases mul_eq_zero.mp h1' with h | h
    · exact absurd h hfac
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h two_ne_zero
      · exact h
  have hE : ∑ χ : Chars, (σ χ : K) * ε χ * B χ = 0 := by
    have hp := hbr 1 2 (by omega)
    have hm := hbr (-1) 2 (by omega)
    rw [bracket_coeff_two] at hp hm
    simp only [one_mul] at hp
    have hm' : ∑ χ : Chars, (σ χ : K) * (B χ + (-1 : K) * ε χ) ^ 2 =
        ∑ χ : Chars, (σ χ : K) * (B χ - ε χ) ^ 2 :=
      Finset.sum_congr rfl fun χ _ => by ring
    rw [hm'] at hm
    have hsub : (n.choose 2 : K) * ((∑ χ : Chars, (σ χ : K) * (B χ + ε χ) ^ 2) -
        (∑ χ : Chars, (σ χ : K) * (B χ - ε χ) ^ 2)) = 0 := by
      linear_combination hp - hm
    have hdiff : (∑ χ : Chars, (σ χ : K) * (B χ + ε χ) ^ 2) -
        (∑ χ : Chars, (σ χ : K) * (B χ - ε χ) ^ 2) =
        4 * ∑ χ : Chars, (σ χ : K) * ε χ * B χ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ => by ring
    rw [hdiff] at hsub
    rcases mul_eq_zero.mp hsub with h | h
    · exact absurd h hfac
    · have h4 : (4 : K) ≠ 0 := by norm_num
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h h4
      · exact h
  rw [bridge_signProbe]
  have hsplit : (∑ χ : Chars, (σ χ : K) * A χ * B χ) =
      (∑ χ : Chars, (σ χ : K) * ε χ * B χ) + ∑ χ : Chars, (σ χ : K) * (A χ - ε χ) * B χ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun χ _ => by ring
  rw [hsplit, hE, hB, add_zero, mul_zero]

end NoGo

/-! ## 7. The padding branch -/

section Padding

variable {Chars : Type*} [Fintype Chars] {K : Type*} [CommRing K] {n : ℕ}

/-- **The padding branch `e(u) = 1`.** The family vanishes automatically to order `n − 3`
(indeed the family polynomial is divisible by `X^(n−2)`), for every `t`, `A`, `B`, `ε`, `w`. -/
theorem character_padding_vanishing (σ : Chars → ℤ) (w : ℤ) (A B ε : Chars → K) {θ' : ℝ}
    (hn : 3 ≤ n) (hθ : θ' * n < ((n - 2 : ℕ) : ℝ)) (t : K) :
    PairVanishes (signProbe σ w (n := n)) θ'
      (charA (K := K) A - charE ε 1) (charB (K := K) B + t • charE ε 1) := by
  intro j hj
  have hj' : j < n - 2 := by
    have : (j : ℝ) < ((n - 2 : ℕ) : ℝ) := lt_of_le_of_lt hj hθ
    exact_mod_cast this
  rw [family_coeff]
  have hL : C (1 - (1 : K)) + X * C (t * 1) = X * C t := by simp
  rw [hL, mul_pow, mul_pow]
  have hpow : (X : K[X]) ^ n = (X : K[X]) ^ (n - 2) * (X : K[X]) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow]
  have hfac : C (n.choose 2 : K) * (X ^ (n - 2) * C t ^ (n - 2)) *
        (∑ χ : Chars, C (σ χ : K) * (C (A χ - ε χ) + X * C (B χ + t * ε χ)) ^ 2) +
      C (w : K) * (X ^ (n - 2) * X ^ 2 * C t ^ n) =
      X ^ (n - 2) * (C (n.choose 2 : K) * C t ^ (n - 2) *
        (∑ χ : Chars, C (σ χ : K) * (C (A χ - ε χ) + X * C (B χ + t * ε χ)) ^ 2) +
        C (w : K) * (X ^ 2 * C t ^ n)) := by ring
  rw [hfac, coeff_X_pow_mul']
  split_ifs with h
  · omega
  · rfl

omit [Fintype Chars] in
/-- In the padding branch the size package of `norm_splitDot_step` forces `P ≤ H`, so the
exponent `c(D+F+4) + H − (θ'−θ)P` cannot become negative through `H` alone. -/
theorem character_padding_proximity {K : Type*} [NormedField K] (ε : Chars → K) {H P : ℝ}
    (he : ∀ i : Idx Chars, ‖charE ε (1 : K) i‖ ≤ Real.exp (H - P)) : P ≤ H := by
  have h1 : ‖charE ε (1 : K) (Sum.inr ())‖ ≤ Real.exp (H - P) := he (Sum.inr ())
  rw [charE, norm_one] at h1
  have h2 : 0 ≤ H - P := by
    by_contra h
    have : Real.exp (H - P) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  linarith

end Padding

/-! ## 8. The packaged statement -/

section Packaged

variable {Chars : Type*} [Fintype Chars] {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- **MA15, packaged (the character-model no-go for `rank-one-hvan`).** For the sign probe
of the character model (MA1 §5 / MA8 / MA9 / MA10), for every data `A, B`, every
perturbation `e = (ε, δ)`, and every rate `θ'`:

* if `e(u) ≠ 1` and the full perturbation family vanishes at `θ'` with `1 ≤ θ'·n`, then the
  bridge readout is the linear form `n(n−1) ∑ χ, σ χ · ε χ · B χ` in the perturbation;
* if `e(u) ≠ 1` and the family vanishes at `θ'` with `2 ≤ θ'·n`, then the readout vanishes;
* if `e(u) = 1`, the family vanishes automatically for `θ'·n < n − 2` (and then
  `character_padding_proximity` shows that the size package forces `P ≤ H`).

Together with the paper-level rigidity of the bridge probe (MA15 §2: every data-independent
bridge-carrying probe of the character model has this form), this closes the node: the full
perturbation-family vanishing at `θ'` can never be the source of a gain in the character
model. -/
theorem MA15_character_hvan (σ : Chars → ℤ) (w : ℤ) (A B ε : Chars → K) (δ : K) {θ' : ℝ}
    (hn : 3 ≤ n) :
    (δ ≠ 1 → (∀ t : K, PairVanishes (signProbe σ w (n := n)) θ'
        (charA (K := K) A - charE ε δ) (charB (K := K) B + t • charE ε δ)) →
      1 ≤ θ' * n →
      splitDot (signProbe σ w (n := n)) 1 (charA (K := K) A) (charB (K := K) B) =
        ((n * (n - 1) : ℕ) : K) * ∑ χ : Chars, (σ χ : K) * ε χ * B χ) ∧
    (δ ≠ 1 → (∀ t : K, PairVanishes (signProbe σ w (n := n)) θ'
        (charA (K := K) A - charE ε δ) (charB (K := K) B + t • charE ε δ)) →
      2 ≤ θ' * n →
      splitDot (signProbe σ w (n := n)) 1 (charA (K := K) A) (charB (K := K) B) = 0) ∧
    (δ = 1 → θ' * n < ((n - 2 : ℕ) : ℝ) → ∀ t : K,
      PairVanishes (signProbe σ w (n := n)) θ'
        (charA (K := K) A - charE ε δ) (charB (K := K) B + t • charE ε δ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hδ hvan hθ1
    exact character_hvan_readout σ w A B ε δ (by omega) hδ hvan hθ1
  · intro hδ hvan hθ2
    exact character_hvan_readout_zero σ w A B ε δ (by omega) hδ hvan hθ2
  · intro hδ hθ t
    rw [hδ]
    exact character_padding_vanishing σ w A B ε hn hθ t

end Packaged

end MA15CharacterHvan

#print axioms MA15CharacterHvan.MA15_character_hvan
#print axioms MA15CharacterHvan.character_hvan_readout
#print axioms MA15CharacterHvan.character_hvan_readout_zero
#print axioms MA15CharacterHvan.character_padding_vanishing
#print axioms MA15CharacterHvan.character_padding_proximity
#print axioms MA15CharacterHvan.bridge_signProbe
#print axioms MA15CharacterHvan.form_signProbe
