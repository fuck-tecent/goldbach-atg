import Mathlib
import atg_type_ii
import ma4_root_degree
import ma10_bridge
import ma11b5_reduced_locus

/-!
# MA12 / B5b1–B5b2: corrected product probe algebra and normalization

This file formalizes the algebraic and normalization package for the MA12
(changed-legs) product construction from `ATG.md` MA11.2.7 / MA12 and
`ATG-probes-v2.tex`:

* the quadratic character form `G(X) = Σ χ(-1)·X_χ²` and bilinear pairing
  `[X,Y] = Σ χ(-1)·X_χ·Y_χ`, with `G(X+zY) = G(X) + 2z[X,Y] + z²G(Y)`;
* the ordered concatenation product probe on the alphabet `Ch ⊕ Y`, with support
  `(χ, χ, y₁, …, y_d)` and coefficient `c · χ(-1) · g(y)`, and the exact factorization
  `P_f(X,Y) = c·G(X)·J(Y)`;
* the affine-line degree-one readout
  `Q₁ = c·(2[A,B]·J(y) + G(A)·J₁)`;
* propagation of fresh-separator order-`R` vanishing to product-probe vanishing;
* the monomial separator `J(y)=y_u^d`: `H(0)=ρ^d`, `H₁=0` on the line with zero fresh
  direction, target nonvanishing, coefficient height, and the exact normalization
  `Q₁=2cρ^d[A,B]`;
* for changed legs satisfying `G(A♯)=G(B♯)=0` and `[A♯,B♯]=S_N`, the full reduced-line
  readout `Q_j = 2cρ^d S_N·t^d` at `j=d+1` and `0` for `j<d+1`.

The arithmetic identities `G(A♯)=G(B♯)=0`, `[A♯,B♯]=S_N` from `ATG-probes-v2.tex`
page 12 are recorded here as explicit hypotheses of the changed-legs theorem; no
Type-II estimate or normalized-gain claim is made.
-/

namespace B1B1Port.MA12

open Polynomial Finset
open scoped BigOperators
open B1B1Port.MA4 B1B1Port.MA10 B1B1Port.MA11B B1B1Port.MA11B5

noncomputable section

/-! ## Character forms `G` and `[·,·]` -/

/-- The signed bilinear pairing `[X,Y] = Σ χ(-1)·X_χ·Y_χ`. -/
def bilinChar {Ch R : Type} [Fintype Ch] [CommRing R]
    (sign : Ch → ℤ) (X Y : Ch → R) : R :=
  ∑ χ : Ch, (sign χ : R) * X χ * Y χ

/-- The pure quadratic character form `G(X) = [X,X] = Σ χ(-1)·X_χ²`. -/
def quadChar {Ch R : Type} [Fintype Ch] [CommRing R]
    (sign : Ch → ℤ) (X : Ch → R) : R :=
  ∑ χ : Ch, (sign χ : R) * X χ ^ 2

/-- `G(X) = [X,X]`. -/
lemma quadChar_eq_bilinChar {Ch R : Type} [Fintype Ch] [CommRing R]
    (sign : Ch → ℤ) (X : Ch → R) :
    quadChar sign X = bilinChar sign X X := by
  unfold quadChar bilinChar
  apply Finset.sum_congr rfl
  intro χ _
  ring

/-- The exact quadratic expansion `G(X+zY)=G(X)+2z[X,Y]+z²G(Y)`. -/
lemma quadChar_add_smul {Ch R : Type} [Fintype Ch] [CommRing R]
    (sign : Ch → ℤ) (X Y : Ch → R) (z : R) :
    quadChar sign (fun χ => X χ + z * Y χ) =
      quadChar sign X + 2 * z * bilinChar sign X Y + z ^ 2 * quadChar sign Y := by
  unfold quadChar bilinChar
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro χ _
  ring

/-- `G(A+zB)` written as a quadratic polynomial in `z`. -/
lemma quadChar_affine_poly {Ch R : Type} [Fintype Ch] [CommRing R]
    (sign : Ch → ℤ) (A B : Ch → R) :
    quadChar sign (fun χ => C (A χ) + X * C (B χ)) =
      C (quadChar sign A) + C (2 * bilinChar sign A B) * X +
        C (quadChar sign B) * X ^ 2 := by
  have h := quadChar_add_smul sign (fun χ => C (A χ)) (fun χ => C (B χ)) (X : R[X])
  have hCq : quadChar sign (fun χ => C (A χ)) = C (quadChar sign A) := by
    unfold quadChar
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro χ _
    simp
  have hCb : bilinChar sign (fun χ => C (A χ)) (fun χ => C (B χ)) =
      C (bilinChar sign A B) := by
    unfold bilinChar
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro χ _
    simp [map_mul]
  have hCqB : quadChar sign (fun χ => C (B χ)) = C (quadChar sign B) := by
    unfold quadChar
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro χ _
    simp
  have hmain : quadChar sign (fun χ => C (A χ) + X * C (B χ)) =
      C (quadChar sign A) + 2 * X * C (bilinChar sign A B) + X ^ 2 * C (quadChar sign B) := by
    simpa [hCq, hCb, hCqB] using h
  rw [hmain]
  simp only [map_mul, map_ofNat]
  ring

/-! ## The ordered product probe on `Ch ⊕ Y` -/

/-- The ordered word with two character slots `χ` followed by the fresh word `w`. -/
def productWord {Ch Y : Type} (d : ℕ) (χ : Ch) (w : Fin d → Y) :
    Fin (d + 2) → Sum Ch Y :=
  fun k =>
    if h : k.val < 2 then Sum.inl χ
    else Sum.inr (w ⟨k.val - 2, by omega⟩)

lemma productWord_apply_zero {Ch Y : Type} (d : ℕ) (χ : Ch) (w : Fin d → Y) :
    productWord d χ w 0 = Sum.inl χ := by
  simp [productWord]

lemma productWord_apply_one {Ch Y : Type} (d : ℕ) (χ : Ch) (w : Fin d → Y) :
    productWord d χ w 1 = Sum.inl χ := by
  simp [productWord]

lemma productWord_apply_succ {Ch Y : Type} (d : ℕ) (χ : Ch) (w : Fin d → Y) (k : Fin d) :
    productWord d χ w ⟨k.val + 2, by omega⟩ = Sum.inr (w k) := by
  have hnot : ¬ k.val + 2 < 2 := by omega
  simp [productWord, hnot]

lemma productWord_injective {Ch Y : Type} (d : ℕ) :
    Function.Injective (fun p : Ch × (Fin d → Y) => productWord d p.1 p.2) := by
  intro p q h
  have h0 := congrFun h 0
  change productWord d p.1 p.2 0 = productWord d q.1 q.2 0 at h0
  rw [productWord_apply_zero, productWord_apply_zero] at h0
  have hχ : p.1 = q.1 := Sum.inl.inj h0
  have hw : p.2 = q.2 := by
    funext k
    have hk := congrFun h ⟨k.val + 2, by omega⟩
    change productWord d p.1 p.2 ⟨k.val + 2, by omega⟩ =
      productWord d q.1 q.2 ⟨k.val + 2, by omega⟩ at hk
    rw [productWord_apply_succ, productWord_apply_succ] at hk
    exact Sum.inr.inj hk
  exact Prod.ext hχ hw

/-- The ordered product probe: coefficient `c·sign(χ)·g(w)` on the support word
`(χ,χ,w)`, and zero off support. -/
def productProbe {Ch Y : Type} [Fintype Ch] [Fintype Y] {d : ℕ}
    (c : ℤ) (sign : Ch → ℤ) (g : (Fin d → Y) → ℤ) :
    (Fin (d + 2) → Sum Ch Y) → ℤ := by
  classical
  exact fun i => ∑ χ : Ch, ∑ w : Fin d → Y,
    if i = productWord d χ w then c * (sign χ * g w) else 0

lemma productProbe_productWord {Ch Y : Type} [Fintype Ch] [Fintype Y] {d : ℕ}
    (c : ℤ) (sign : Ch → ℤ) (g : (Fin d → Y) → ℤ) (χ : Ch) (w : Fin d → Y) :
    productProbe c sign g (productWord d χ w) = c * (sign χ * g w) := by
  classical
  unfold productProbe
  rw [Finset.sum_eq_single χ]
  · rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hne
      have hword : productWord d χ w ≠ productWord d χ w' := by
        intro h
        have hw : w = w' := by
          funext k
          have hk := congrFun h ⟨k.val + 2, by omega⟩
          change productWord d χ w ⟨k.val + 2, by omega⟩ =
            productWord d χ w' ⟨k.val + 2, by omega⟩ at hk
          rw [productWord_apply_succ, productWord_apply_succ] at hk
          exact Sum.inr.inj hk
        exact hne hw.symm
      rw [ite_eq_right hword]
    · intro h
      simp at h
  · intro χ' _ hne
    apply Finset.sum_eq_zero
    intro w' _
    have hword : productWord d χ w ≠ productWord d χ' w' := by
      intro h
      have h0 := congrFun h 0
      change productWord d χ w 0 = productWord d χ' w' 0 at h0
      rw [productWord_apply_zero, productWord_apply_zero] at h0
      exact hne (Sum.inl.inj h0).symm
    rw [ite_eq_right hword]
  · intro h
    simp at h

lemma productProbe_eq_zero_of_not_support {Ch Y : Type} [Fintype Ch] [Fintype Y] {d : ℕ}
    (c : ℤ) (sign : Ch → ℤ) (g : (Fin d → Y) → ℤ)
    (i : Fin (d + 2) → Sum Ch Y)
    (h : ∀ χ w, i ≠ productWord d χ w) :
    productProbe c sign g i = 0 := by
  classical
  unfold productProbe
  apply Finset.sum_eq_zero
  intro χ _
  apply Finset.sum_eq_zero
  intro w _
  simp [h χ w]

/-- Restriction of a leg on `Ch ⊕ Y` to the character alphabet. -/
def charLeg {Ch Y R : Type} (x : Sum Ch Y → R) : Ch → R :=
  fun χ => x (Sum.inl χ)

/-- Restriction of a leg on `Ch ⊕ Y` to the fresh alphabet. -/
def freshLeg {Ch Y R : Type} (x : Sum Ch Y → R) : Y → R :=
  fun y => x (Sum.inr y)

/-- Product of the character factors along an ordered product word. -/
lemma prod_productWord {Ch Y R : Type} [CommRing R] {d : ℕ}
    (χ : Ch) (w : Fin d → Y) (x : Sum Ch Y → R) :
    (∏ k : Fin (d + 2), x (productWord d χ w k)) =
      x (Sum.inl χ) ^ 2 * ∏ k : Fin d, x (Sum.inr (w k)) := by
  classical
  have hstep1 : (∏ k : Fin (d + 2), x (productWord d χ w k)) =
      x (Sum.inl χ) * ∏ k : Fin (d + 1), x (productWord d χ w k.succ) := by
    rw [Fin.prod_univ_succ]
    simp [productWord_apply_zero]
  have hstep2 : (∏ k : Fin (d + 1), x (productWord d χ w k.succ)) =
      x (Sum.inl χ) * ∏ k : Fin d, x (Sum.inr (w k)) := by
    rw [Fin.prod_univ_succ]
    have h1 : productWord d χ w (0 : Fin (d + 1)).succ = Sum.inl χ := by
      change productWord d χ w 1 = Sum.inl χ
      exact productWord_apply_one d χ w
    rw [h1]
    apply congrArg (fun z => x (Sum.inl χ) * z)
    apply Finset.prod_congr rfl
    intro k _
    have hword : productWord d χ w k.succ.succ = Sum.inr (w k) := by
      have hnot : ¬ (k.succ.succ : Fin (d + 2)).val < 2 := by
        simp only [Fin.val_succ]
        omega
      have hidx : (⟨(k.succ.succ : Fin (d + 2)).val - 2, by omega⟩ : Fin d) = k := by
        ext
        simp only [Fin.val_succ]
        omega
      simp only [productWord]
      rw [dif_neg hnot, hidx]
    rw [hword]
  rw [hstep1, hstep2]
  ring

/-- **B5b1 product factorization.** The form of the ordered product probe is
`c·G(X)·J(y)`. -/
theorem form_productProbe {Ch Y R : Type} [Fintype Ch] [Fintype Y] [CommRing R] {d : ℕ}
    (c : ℤ) (sign : Ch → ℤ) (g : (Fin d → Y) → ℤ) (x : Sum Ch Y → R) :
    form (productProbe c sign g) x =
      (c : R) * quadChar sign (charLeg x) * form g (freshLeg x) := by
  classical
  unfold form productProbe quadChar charLeg freshLeg
  push_cast
  have h1 : ∀ i : Fin (d + 2) → Sum Ch Y,
      (∑ χ : Ch, ∑ w : Fin d → Y,
        if i = productWord d χ w then (c : R) * ((sign χ : R) * (g w : R)) else 0) *
        ∏ k : Fin (d + 2), x (i k)
      = ∑ χ : Ch, ∑ w : Fin d → Y,
          (if i = productWord d χ w then
            (c : R) * ((sign χ : R) * (g w : R)) else 0) *
            ∏ k : Fin (d + 2), x (i k) := by
    intro i
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro χ _
    rw [Finset.sum_mul]
  simp_rw [h1]
  have h2 :
      (∑ i : Fin (d + 2) → Sum Ch Y,
        ∑ χ : Ch, ∑ w : Fin d → Y,
          (if i = productWord d χ w then
            (c : R) * ((sign χ : R) * (g w : R)) else 0) *
            ∏ k : Fin (d + 2), x (i k))
      = ∑ χ : Ch, ∑ w : Fin d → Y,
          (c : R) * ((sign χ : R) * (g w : R)) *
            ∏ k : Fin (d + 2), x (productWord d χ w k) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single (productWord d χ w)]
    · simp
    · intro i _ hi
      rw [ite_eq_right hi]
      simp
    · intro h
      simp at h
  rw [h2]
  simp_rw [prod_productWord]
  calc
    (∑ χ : Ch, ∑ w : Fin d → Y,
        (c : R) * ((sign χ : R) * (g w : R)) *
          (x (Sum.inl χ) ^ 2 * ∏ k : Fin d, x (Sum.inr (w k))))
        = ∑ χ : Ch, (c : R) * ((sign χ : R) * x (Sum.inl χ) ^ 2) *
            (∑ w : Fin d → Y, (g w : R) * ∏ k : Fin d, x (Sum.inr (w k))) := by
            apply Finset.sum_congr rfl
            intro χ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro w _
            ring
    _ = (c : R) * (∑ χ : Ch, (sign χ : R) * x (Sum.inl χ) ^ 2) *
          (∑ w : Fin d → Y, (g w : R) * ∏ k : Fin d, x (Sum.inr (w k))) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- The form of the ordered product probe at the complex/integral target. -/
lemma form_productProbe_target {Ch Y : Type} [Fintype Ch] [Fintype Y] {d : ℕ}
    (c : ℤ) (sign : Ch → ℤ) (g : (Fin d → Y) → ℤ) (Yt : Sum Ch Y → ℤ) :
    form (productProbe c sign g) (fun i => (Yt i : ℂ)) =
      (c : ℂ) * quadChar sign (fun χ => (Yt (Sum.inl χ) : ℂ)) *
        form g (fun y => (Yt (Sum.inr y) : ℂ)) := by
  rw [form_productProbe]
  rfl

/-! ## Affine-line readout identities for B5b1 -/

/-- Coefficient identity for fresh forms: the coefficient of `z^j` in
`J(y+z y')` is `splitDot g j y y'`. -/
lemma coeff_fresh_form_affine {Y R : Type} [Fintype Y] [CommRing R] {d : ℕ}
    (g : (Fin d → Y) → ℤ) (y y' : Y → R) (j : ℕ) :
    (form g (fun i => C (y i) + X * C (y' i))).coeff j = splitDot g j y y' := by
  classical
  unfold form splitDot splitPower
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro w _
  have hcast : ((g w : ℤ) : R[X]) = C ((g w : ℤ) : R) := by simp
  rw [hcast, Polynomial.coeff_C_mul]

/-- Coefficient at `X` of `C c * (A + B X + C X²) * Q`. -/
lemma coeff_one_quad_mul {R : Type} [CommRing R]
    (c qA qB qC : R) (Q : R[X]) :
    (C c * (C qA + C (2 * qB) * X + C qC * X ^ 2) * Q).coeff 1 =
      c * (qA * Q.coeff 1 + (2 * qB) * Q.coeff 0) := by
  have hsplit : C c * (C qA + C (2 * qB) * X + C qC * X ^ 2) * Q =
      C (c * qA) * Q + C (c * (2 * qB)) * (X * Q) +
        C (c * qC) * (X ^ 2 * Q) := by
    simp only [map_mul]
    ring
  have h1 : (C (c * qA) * Q).coeff 1 = c * qA * Q.coeff 1 := by
    rw [Polynomial.coeff_C_mul]
  have h2 : (C (c * (2 * qB)) * (X * Q)).coeff 1 = c * (2 * qB) * Q.coeff 0 := by
    rw [Polynomial.coeff_C_mul]
    have hx : (X * Q).coeff 1 = Q.coeff 0 := by
      simpa using (Polynomial.coeff_X_mul Q 0)
    rw [hx]
  have h3 : (C (c * qC) * (X ^ 2 * Q)).coeff 1 = 0 := by
    rw [Polynomial.coeff_C_mul]
    have hx : (X ^ 2 * Q).coeff 1 = 0 := by
      rw [show (X : R[X]) ^ 2 * Q = X * (X * Q) by ring]
      have hx1 : (X * (X * Q)).coeff 1 = (X * Q).coeff 0 := by
        simpa using (Polynomial.coeff_X_mul (X * Q) 0)
      rw [hx1]
      simp
    rw [hx, mul_zero]
  rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_add, h1, h2, h3]
  ring

/-- **B5b1 exact degree-one readout.** On arbitrary legs,
`Q₁ = c·(2[A,B]·J(y) + G(A)·J₁)`. -/
theorem splitDot_productProbe_one {Ch Y R : Type} [Fintype Ch] [Fintype Y] [CommRing R]
    {d : ℕ} (c : ℤ) (sign : Ch → ℤ) (g : (Fin d → Y) → ℤ)
    (a b : Sum Ch Y → R) :
    splitDot (productProbe c sign g) 1 a b =
      (c : R) * (2 * bilinChar sign (charLeg a) (charLeg b) * form g (freshLeg a) +
        quadChar sign (charLeg a) * splitDot g 1 (freshLeg a) (freshLeg b)) := by
  rw [← lineForm_coeff (productProbe c sign g) 1 a b]
  have hline : lineForm (productProbe c sign g) a b =
      form (productProbe c sign g) (fun i => C (a i) + X * C (b i)) := rfl
  rw [hline, form_productProbe]
  let Q : R[X] := form g (fun y => C (freshLeg a y) + X * C (freshLeg b y))
  have hcpoly : ((c : ℤ) : R[X]) = C (c : R) := by
    exact (map_intCast (Polynomial.C : R →+* R[X]) c).symm
  have hchar :
      quadChar sign (charLeg (fun i => C (a i) + X * C (b i))) =
        C (quadChar sign (charLeg a)) +
          C (2 * bilinChar sign (charLeg a) (charLeg b)) * X +
          C (quadChar sign (charLeg b)) * X ^ 2 := by
    change quadChar sign (fun χ => C (charLeg a χ) + X * C (charLeg b χ)) = _
    exact quadChar_affine_poly sign (charLeg a) (charLeg b)
  have hfresh : form g (freshLeg (fun i => C (a i) + X * C (b i))) = Q := rfl
  rw [hcpoly, hchar, hfresh]
  rw [coeff_one_quad_mul (c : R) (quadChar sign (charLeg a))
    (bilinChar sign (charLeg a) (charLeg b))
    (quadChar sign (charLeg b)) Q]
  have hQ1 : Q.coeff 1 = splitDot g 1 (freshLeg a) (freshLeg b) :=
    coeff_fresh_form_affine g (freshLeg a) (freshLeg b) 1
  have hQ0 : Q.coeff 0 = form g (freshLeg a) := by
    rw [show Q.coeff 0 = splitDot g 0 (freshLeg a) (freshLeg b) from
      coeff_fresh_form_affine g (freshLeg a) (freshLeg b) 0]
    rw [splitDot_zero_eq_form]
  rw [hQ1, hQ0]
  ring

/-- Fresh form `J(y+z y')` is divisible by `z^j` if the fresh probe vanishes through
order `j`, and therefore the product probe vanishes through the same order. -/
theorem splitDot_productProbe_eq_zero_of_fresh_vanishing
    {Ch Y R : Type} [Fintype Ch] [Fintype Y] [CommRing R] {d : ℕ}
    (c : ℤ) (sign : Ch → ℤ) (g : (Fin d → Y) → ℤ)
    (a b : Sum Ch Y → R) (Rord j : ℕ)
    (hvan : ∀ i < Rord, splitDot g i (freshLeg a) (freshLeg b) = 0)
    (hj : j < Rord) :
    splitDot (productProbe c sign g) j a b = 0 := by
  have hline : lineForm (productProbe c sign g) a b =
      C (c : R) * quadChar sign (fun χ => C (charLeg a χ) + X * C (charLeg b χ)) *
        form g (fun y => C (freshLeg a y) + X * C (freshLeg b y)) := by
    rw [show lineForm (productProbe c sign g) a b =
        form (productProbe c sign g) (fun i => C (a i) + X * C (b i)) from rfl]
    rw [form_productProbe]
    rfl
  rw [← lineForm_coeff (productProbe c sign g) j a b, hline]
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hx' : x.1 + x.2 = j := by simpa using hx
  have hx2 : x.2 ≤ j := by omega
  have hzero : (form g (fun y => C (freshLeg a y) + X * C (freshLeg b y))).coeff x.2 = 0 := by
    rw [coeff_fresh_form_affine g (freshLeg a) (freshLeg b) x.2]
    exact hvan x.2 (lt_of_le_of_lt hx2 hj)
  rw [hzero, mul_zero]

/-! ## Monomial separator and B5b2 normalization -/

/-- The monomial separator probe on the fresh alphabet: support on the constant word
`u^d`, with coefficient `1`. -/
def monomialProbe {Y : Type} (u : Y) (d : ℕ) : (Fin d → Y) → ℤ := by
  classical
  exact fun w => if ∀ k : Fin d, w k = u then 1 else 0

/-- The monomial separator has form `J(y) = y_u^d`. -/
lemma form_monomialProbe {Y R : Type} [Fintype Y] [CommRing R] {d : ℕ}
    (u : Y) (y : Y → R) :
    form (monomialProbe u d) y = y u ^ d := by
  classical
  unfold form monomialProbe
  let w0 : Fin d → Y := fun _ => u
  rw [Finset.sum_eq_single w0]
  · simp [w0]
  · intro w _ hw
    have hnot : ¬ ∀ k : Fin d, w k = u := by
      intro h
      apply hw
      funext k
      exact h k
    simp [hnot]
  · intro h
    simp at h

/-- On a line with zero fresh direction, the monomial separator has `H₁ = 0`. -/
lemma splitDot_monomialProbe_one_zero_direction {Y R : Type} [Fintype Y] [CommRing R]
    {d : ℕ} (u : Y) (y : Y → R) :
    splitDot (monomialProbe u d) 1 y (0 : Y → R) = 0 := by
  classical
  unfold splitDot
  apply Finset.sum_eq_zero
  intro w _
  rw [splitPower_sum, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro s hs
  have hcard : s.card = 1 := (Finset.mem_powersetCard.mp hs).2
  simp only [Pi.zero_apply]
  rw [Finset.prod_const, hcard]
  simp

/-- Exact target value of the product probe at an integral target:
`F(Y) = c·G(Y_chars)·Y(fresh u)^d`. -/
lemma form_productProbe_target_eq {Ch Y : Type} [Fintype Ch] [Fintype Y] {d : ℕ}
    (c : ℤ) (sign : Ch → ℤ) (u : Y) (Yt : Sum Ch Y → ℤ) :
    form (productProbe c sign (monomialProbe u d)) (fun i => (Yt i : ℂ)) =
      (c : ℂ) * quadChar sign (fun χ => (Yt (Sum.inl χ) : ℂ)) *
        (Yt (Sum.inr u) : ℂ) ^ d := by
  rw [form_productProbe_target, form_monomialProbe]

/-- **B5b2 nondegeneracy.** With nonzero `c`, nonvanishing character target form, and
nonzero fresh target coordinate, the product probe is nonzero at the integral target. -/
theorem form_productProbe_target_ne_zero {Ch Y : Type} [Fintype Ch] [Fintype Y] {d : ℕ}
    (c : ℤ) (sign : Ch → ℤ) (u : Y) (Yt : Sum Ch Y → ℤ)
    (hc : c ≠ 0)
    (hG : quadChar sign (fun χ => (Yt (Sum.inl χ) : ℂ)) ≠ 0)
    (hYu : Yt (Sum.inr u) ≠ 0) :
    form (productProbe c sign (monomialProbe u d)) (fun i => (Yt i : ℂ)) ≠ 0 := by
  rw [form_productProbe_target_eq]
  apply mul_ne_zero
  · exact mul_ne_zero (by exact_mod_cast hc) hG
  · exact pow_ne_zero d (by exact_mod_cast hYu)

/-- **B5b2 readout normalization with monomial separator.** With zero fresh direction,
`Q₁ = 2c·[A,B]·ρ^d`, where `ρ = (freshLeg a) u`. -/
theorem splitDot_productProbe_monomial_one {Ch Y R : Type} [Fintype Ch] [Fintype Y]
    [CommRing R] {d : ℕ} (c : ℤ) (sign : Ch → ℤ) (u : Y)
    (a b : Sum Ch Y → R) (hb : freshLeg b = 0) :
    splitDot (productProbe c sign (monomialProbe u d)) 1 a b =
      (c : R) * (2 * bilinChar sign (charLeg a) (charLeg b) * (freshLeg a u) ^ d) := by
  rw [splitDot_productProbe_one]
  rw [form_monomialProbe]
  have hzero : splitDot (monomialProbe u d) 1 (freshLeg a) (freshLeg b) = 0 := by
    rw [hb]
    exact splitDot_monomialProbe_one_zero_direction u (freshLeg a)
  rw [hzero, mul_zero, add_zero]

/-- **B5b2 changed-legs readout.** If changed legs satisfy `G(A♯)=G(B♯)=0` and
`[A♯,B♯]=S`, then with fresh direction zero and fresh base value `ρ`,
`Q₁ = 2c·S·ρ^d`. -/
theorem splitDot_productProbe_changed_readout {Ch Y R : Type} [Fintype Ch] [Fintype Y]
    [CommRing R] {d : ℕ} (c : ℤ) (sign : Ch → ℤ) (u : Y)
    (a b : Sum Ch Y → R) (S ρ : R) (hb : freshLeg b = 0)
    (hfresh : freshLeg a u = ρ)
    (_hGA : quadChar sign (charLeg a) = 0)
    (hS : bilinChar sign (charLeg a) (charLeg b) = S) :
    splitDot (productProbe c sign (monomialProbe u d)) 1 a b =
      2 * (c : R) * S * ρ ^ d := by
  rw [splitDot_productProbe_monomial_one c sign u a b hb, hfresh, hS]
  ring

/-- **B5b1/B5b2 reduced-line coefficient formula** for the monomial separator and
arbitrary character legs. The reduced line has zero fresh base and fresh direction
supported at `u` with value `τ`; then
`Q_j = c·τ^d·(G(A) at j=d, 2[A,B] at j=d+1, G(B) at j=d+2)`. -/
theorem splitDot_productProbe_monomial_reduced_line {Ch Y R : Type}
    [Fintype Ch] [Fintype Y] [DecidableEq Y] [CommRing R] {d : ℕ}
    (c : ℤ) (sign : Ch → ℤ) (u : Y) (aR bR : Sum Ch Y → R)
    (τ : R) (hFreshA : ∀ y, freshLeg aR y = 0)
    (hFreshB : ∀ y, freshLeg bR y = if y = u then τ else 0) (j : ℕ) :
    splitDot (productProbe c sign (monomialProbe u d)) j aR bR =
      if j = d then (c : R) * quadChar sign (charLeg aR) * τ ^ d
      else if j = d + 1 then (c : R) * (2 * bilinChar sign (charLeg aR) (charLeg bR)) * τ ^ d
      else if j = d + 2 then (c : R) * quadChar sign (charLeg bR) * τ ^ d
      else 0 := by
  -- use lineForm factorization and coefficient extraction
  have hfresh_poly : ∀ y : Y → R,
      form (monomialProbe u d) y = y u ^ d := form_monomialProbe u
  rw [← lineForm_coeff]
  have hline : lineForm (productProbe c sign (monomialProbe u d)) aR bR =
      C (c : R) *
        (C (quadChar sign (charLeg aR)) +
          C (2 * bilinChar sign (charLeg aR) (charLeg bR)) * X +
          C (quadChar sign (charLeg bR)) * X ^ 2) *
        (C (freshLeg aR u) + X * C (freshLeg bR u)) ^ d := by
    rw [show lineForm (productProbe c sign (monomialProbe u d)) aR bR =
        form (productProbe c sign (monomialProbe u d))
          (fun i => C (aR i) + X * C (bR i)) from rfl]
    rw [form_productProbe]
    congr 1
    · congr 1
      change quadChar sign (fun χ => C (charLeg aR χ) + X * C (charLeg bR χ)) = _
      exact quadChar_affine_poly sign (charLeg aR) (charLeg bR)
    · change form (monomialProbe u d)
          (fun y => C (freshLeg aR y) + X * C (freshLeg bR y)) = _
      rw [form_monomialProbe]
  rw [hline, hFreshA u, hFreshB u]
  have hpow : (X * C τ) ^ d = C (τ ^ d) * X ^ d := by
    rw [mul_pow, ← map_pow, mul_comm]
  -- rewrite and calculate coefficients
  rw [map_zero, zero_add, ite_eq_left rfl]
  rw [hpow]
  -- now coefficient of C(c) * (A + B X + C X²) * (C(τ^d) X^d)
  -- normalize to explicit polynomial
  have hcoeff : (C (c : R) *
      (C (quadChar sign (charLeg aR)) +
        C (2 * bilinChar sign (charLeg aR) (charLeg bR)) * X +
        C (quadChar sign (charLeg bR)) * X ^ 2) *
      (C (τ ^ d) * X ^ d)).coeff j =
      if j = d then (c : R) * quadChar sign (charLeg aR) * τ ^ d
      else if j = d + 1 then (c : R) * (2 * bilinChar sign (charLeg aR) (charLeg bR)) * τ ^ d
      else if j = d + 2 then (c : R) * quadChar sign (charLeg bR) * τ ^ d
      else 0 := by
    -- rewrite product as sum of three monomials
    have hsplit : C (c : R) *
        (C (quadChar sign (charLeg aR)) +
          C (2 * bilinChar sign (charLeg aR) (charLeg bR)) * X +
          C (quadChar sign (charLeg bR)) * X ^ 2) *
        (C (τ ^ d) * X ^ d) =
        C ((c : R) * quadChar sign (charLeg aR) * τ ^ d) * X ^ d +
        C ((c : R) * (2 * bilinChar sign (charLeg aR) (charLeg bR)) * τ ^ d) * X ^ (d + 1) +
        C ((c : R) * quadChar sign (charLeg bR) * τ ^ d) * X ^ (d + 2) := by
      simp only [map_mul, map_ofNat]
      ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_add]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hj0 : j = d
    · have h1 : j ≠ d + 1 := by omega
      have h2 : j ≠ d + 2 := by omega
      simp [hj0, h1, h2]
    · by_cases hj1 : j = d + 1
      · have h2 : j ≠ d + 2 := by omega
        simp [hj0, hj1, h2]
      · by_cases hj2 : j = d + 2
        · simp [hj0, hj1, hj2]
        · simp [hj0, hj1, hj2]
  exact hcoeff

/-- **Changed-legs reduced-line vanishing and exact `d+1` coefficient.** If
`G(A♯)=G(B♯)=0` and `[A♯,B♯]=S`, the monomial product has `Q₁=2cρ^d S` on the
original line and vanishes through order `d` on every reduced line, with nonzero
`(d+1)`-coefficient `2cρ^d S t^d`. -/
theorem splitDot_productProbe_changed_reduced_line {Ch Y R : Type}
    [Fintype Ch] [Fintype Y] [DecidableEq Y] [CommRing R] [CharZero R] {d : ℕ}
    (c : ℤ) (sign : Ch → ℤ) (u : Y) (aR bR : Sum Ch Y → R)
    (τ S : R) (hFreshA : ∀ y, freshLeg aR y = 0)
    (hFreshB : ∀ y, freshLeg bR y = if y = u then τ else 0)
    (hGA : quadChar sign (charLeg aR) = 0)
    (hGB : quadChar sign (charLeg bR) = 0)
    (hS : bilinChar sign (charLeg aR) (charLeg bR) = S)
    (j : ℕ) :
    splitDot (productProbe c sign (monomialProbe u d)) j aR bR =
      if j = d + 1 then 2 * (c : R) * S * τ ^ d else 0 := by
  rw [splitDot_productProbe_monomial_reduced_line c sign u aR bR τ hFreshA hFreshB j,
    hGA, hGB, hS]
  by_cases hj : j = d + 1
  · have hnd : j ≠ d := by omega
    have hnd2 : j ≠ d + 2 := by omega
    simp [hj, hnd, hnd2]
    ring
  · by_cases hjd : j = d
    · simp [hj, hjd]
    · by_cases hjd2 : j = d + 2
      · simp [hj, hjd, hjd2]
      · simp [hj, hjd, hjd2]

/-! ## Coefficient height -/

/-- Coefficient height of the product probe: if `|c|≤1`, `|signχ|≤1`, and
`|g w|≤exp(F·d)`, then all coefficients are bounded by `exp(F·(d+2))` for `F≥0`. -/
lemma abs_productProbe_le_exp {Ch Y : Type} [Fintype Ch] [Fintype Y] {d : ℕ}
    (c : ℤ) (sign : Ch → ℤ) (g : (Fin d → Y) → ℤ)
    {F : ℝ} (hF : 0 ≤ F)
    (hc : |(c : ℝ)| ≤ 1)
    (hsign : ∀ χ, |(sign χ : ℝ)| ≤ 1)
    (hg : ∀ w, |(g w : ℝ)| ≤ Real.exp (F * d))
    (i : Fin (d + 2) → Sum Ch Y) :
    |(productProbe c sign g i : ℝ)| ≤ Real.exp (F * (d + 2 : ℕ)) := by
  classical
  by_cases hsupp : ∃ χ w, i = productWord d χ w
  · obtain ⟨χ, w, rfl⟩ := hsupp
    rw [productProbe_productWord]
    have hmul : |((c * (sign χ * g w) : ℤ) : ℝ)| =
        |(c : ℝ)| * |(sign χ : ℝ)| * |(g w : ℝ)| := by
      simp [abs_mul, mul_assoc]
    rw [hmul]
    have hc1 : |(c : ℝ)| * |(sign χ : ℝ)| ≤ 1 := by
      calc
        |(c : ℝ)| * |(sign χ : ℝ)| ≤ 1 * 1 :=
          mul_le_mul hc (hsign χ) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hbound : |(c : ℝ)| * |(sign χ : ℝ)| * |(g w : ℝ)| ≤
        Real.exp (F * d) := by
      calc
        |(c : ℝ)| * |(sign χ : ℝ)| * |(g w : ℝ)| =
            (|(c : ℝ)| * |(sign χ : ℝ)|) * |(g w : ℝ)| := by ring
        _ ≤ 1 * Real.exp (F * d) :=
          mul_le_mul hc1 (hg w) (abs_nonneg _) (by norm_num)
        _ = Real.exp (F * d) := by rw [one_mul]
    refine hbound.trans ?_
    apply Real.exp_le_exp.mpr
    have hd2 : (d : ℝ) ≤ (d + 2 : ℕ) := by exact_mod_cast Nat.le_add_right d 2
    exact mul_le_mul_of_nonneg_left hd2 hF
  · have hzero : productProbe c sign g i = 0 := by
      apply productProbe_eq_zero_of_not_support
      intro χ w h
      exact hsupp ⟨χ, w, h⟩
    rw [hzero]
    simp [le_of_lt (Real.exp_pos _)]

/-- For the monomial separator, `g` has coefficient height `1` and `sign` from the
integer character sign has height at most `1`; taking `c=1` gives `F=0` height `1`. -/
lemma abs_productProbe_monomial_le {Ch Y : Type} [Fintype Ch] [Fintype Y] {d : ℕ}
    (c : ℤ) (sign : Ch → ℤ) (u : Y)
    (hc : |(c : ℝ)| ≤ 1)
    (hsign : ∀ χ, |(sign χ : ℝ)| ≤ 1)
    (i : Fin (d + 2) → Sum Ch Y) :
    |(productProbe c sign (monomialProbe u d) i : ℝ)| ≤ 1 := by
  have hg : ∀ w, |(monomialProbe u d w : ℝ)| ≤ Real.exp (0 * d) := by
    intro w
    simp only [zero_mul, Real.exp_zero]
    by_cases h : ∀ k : Fin d, w k = u
    · simp [monomialProbe, h]
    · simp [monomialProbe, h]
  have h := abs_productProbe_le_exp c sign (monomialProbe u d) (F := 0)
    (by norm_num) hc hsign hg i
  simpa using h

/-- The integer character sign `χ(-1) ∈ {±1}` has absolute value at most one. -/
lemma abs_charSign_le_one (N : ℕ) (χ : DirichletCharacter ℂ N) :
    |(charSign N χ : ℝ)| ≤ 1 := by
  rcases charSign_mem N χ with h | h <;> simp [h]

/-- Monomial productprobe coefficient height one with the actual character sign. -/
lemma abs_productProbe_charSign_monomial_le {Y : Type} [Fintype Y] {d : ℕ}
    (N : ℕ) (c : ℤ) (u : Y) (hc : |(c : ℝ)| ≤ 1)
    (i : Fin (d + 2) → Sum (DirichletCharacter ℂ N) Y) :
    |(productProbe c (charSign N) (monomialProbe u d) i : ℝ)| ≤ 1 :=
  abs_productProbe_monomial_le c (charSign N) u hc (abs_charSign_le_one N) i

end

end B1B1Port.MA12
