import Mathlib

/-!
# ATG Type-II interface: the exact Frobenius encoding

For a prime `p > N/2` and positive `m n` with `2 * m * n < N`, the
incidence relation `p = N - m * n` is equivalent to the local Frobenius
identity `z ^ N = z ^ (m * n + 1)` on `ZMod p`.  This file records the
exact algebraic identity and the associated Frobenius-test polynomial
factorization used by the direct Arithmetic Tensor Geometry (ATG) route
to the Goldbach Type-II contribution.
-/

namespace B1B1Port.ATGTypeII

/--
For a prime `p > N/2` and positive `m, n` with `2*m*n < N`, the local Frobenius
identity `z^N = z^(m*n+1)` for every `z : ZMod p` holds exactly when `p = N - m*n`.
-/
theorem frobenius_typeII_iff
    {N p m n : ℕ} (hp : p.Prime) (hpgt : N < 2 * p)
    (hmn1 : 1 ≤ m * n) (hmnlt : 2 * (m * n) < N) :
    (∀ z : ZMod p, z ^ N = z ^ (m * n + 1)) ↔ p = N - m * n := by
  have : Fact p.Prime := ⟨hp⟩
  have hmn_le : m * n ≤ N := by omega
  constructor
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have horder : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units]
    have hcast : ((g : (ZMod p)ˣ) : ZMod p) ^ N =
        ((g : (ZMod p)ˣ) : ZMod p) ^ (m * n + 1) := h (g : ZMod p)
    have hsub : m * n + 1 ≤ N := by omega
    have hpow : (((g : (ZMod p)ˣ) : ZMod p)) ^ (N - (m * n + 1)) = 1 := by
      have hcancel : ((g : (ZMod p)ˣ) : ZMod p) ^ (m * n + 1) *
          ((g : (ZMod p)ˣ) : ZMod p) ^ (N - (m * n + 1)) =
          ((g : (ZMod p)ˣ) : ZMod p) ^ N := by
        rw [← pow_add, Nat.add_sub_cancel' hsub]
      have hg0 : ((g : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero g
      exact mul_left_cancel₀ (pow_ne_zero _ hg0) (by rw [hcancel, ← hcast, mul_one])
    have horder_cast : orderOf ((g : (ZMod p)ˣ) : ZMod p) = p - 1 := by
      rw [← horder]
      exact orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective g
    have hdvd : p - 1 ∣ N - (m * n + 1) := by
      rw [← horder_cast]
      exact orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < N - (m * n + 1) := by omega
    have hlt : N - (m * n + 1) < 2 * (p - 1) := by
      have hp2 : 2 ≤ p := hp.two_le
      omega
    obtain ⟨k, hk⟩ := hdvd
    have hkpos : 0 < k := by
      by_contra hk0
      have : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst this
      simp at hk
      omega
    have hklt : k < 2 := by
      rw [hk] at hlt
      have hp1pos : 0 < p - 1 := by have := hp.two_le; omega
      have hk2 : k * (p - 1) < 2 * (p - 1) := by
        rw [mul_comm k (p - 1)]
        exact hlt
      exact (Nat.mul_lt_mul_right hp1pos).mp hk2
    have hk1 : k = 1 := by omega
    rw [hk1] at hk
    simp at hk
    omega
  · intro heq z
    have hpge : m * n ≤ p := by omega
    have hN : N = p + m * n := by omega
    rw [hN, pow_add, ZMod.pow_card, pow_succ]
    ring

/--
If `p = N - m*n`, then over `ZMod p` the Frobenius test polynomial factors as
`X^(m*n+1) - X^N = X^(m*n) * (X - X^p)`.
-/
theorem goldbach_polynomial_factor
    {N p m n : ℕ} (heq : p = N - m * n) (hmn : m * n ≤ N) :
    (Polynomial.X ^ (m * n + 1) - Polynomial.X ^ N : Polynomial (ZMod p)) =
      Polynomial.X ^ (m * n) * (Polynomial.X - Polynomial.X ^ p) := by
  have hN : N = p + m * n := by omega
  rw [hN]
  calc
    (Polynomial.X ^ (m * n + 1) - Polynomial.X ^ (p + m * n) : Polynomial (ZMod p))
        = Polynomial.X ^ (m * n + 1) - Polynomial.X ^ (m * n + p) := by
          rw [Nat.add_comm p (m * n)]
    _ = Polynomial.X ^ (m * n) * Polynomial.X - Polynomial.X ^ (m * n) * Polynomial.X ^ p := by
          rw [pow_succ, ← pow_add]
    _ = Polynomial.X ^ (m * n) * (Polynomial.X - Polynomial.X ^ p) := by ring

/--
The Frobenius test polynomial vanishes on all of `ZMod p` exactly when `p = N - m*n`,
in the range of the Goldbach Type-II encoding.
-/
theorem goldbach_polynomial_vanishes_iff
    {N p m n : ℕ} (hp : p.Prime) (hpgt : N < 2 * p)
    (hmn1 : 1 ≤ m * n) (hmnlt : 2 * (m * n) < N) :
    (∀ z : ZMod p,
      (Polynomial.X ^ (m * n + 1) - Polynomial.X ^ N : Polynomial (ZMod p)).eval z = 0) ↔
      p = N - m * n := by
  have h := frobenius_typeII_iff (N := N) (p := p) (m := m) (n := n) hp hpgt hmn1 hmnlt
  rw [← h]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  constructor
  · intro hz z
    have := hz z
    exact (sub_eq_zero.mp this).symm
  · intro hz z
    exact sub_eq_zero.mpr (hz z).symm

/--
The pure `z`-leg `E_{N,p}(m,n,z) = z^(m*n+1)` of the Frobenius test tensor.
The exponent couples `m` and `n`, so this component is not a pure tensor on the
separated three-leg layout.
-/
def frobeniusComponent (p : ℕ) (m n : ℕ) (z : ZMod p) : ZMod p :=
  z ^ (m * n + 1)

/--
The pure constant-exponent leg `J_{N,p}(m,n,z) = z^N` of the Frobenius test tensor.
It ignores `m` and `n` and is pure on the separated layout.
-/
def targetComponent (N p : ℕ) (_m _n : ℕ) (z : ZMod p) : ZMod p :=
  z ^ N

/--
The three-index Frobenius incidence tensor on the separated layout `(m,n,z)`:
`T_{N,p}(m,n,z) = z^(m*n+1) - z^N` in `ZMod p`.
-/
def incidenceTensor (N p : ℕ) (m n : ℕ) (z : ZMod p) : ZMod p :=
  frobeniusComponent p m n z - targetComponent N p m n z

@[simp] theorem incidenceTensor_apply (N p m n : ℕ) (z : ZMod p) :
    incidenceTensor N p m n z = z ^ (m * n + 1) - z ^ N := rfl

/-- A tensor on the separated three-site layout `(m,n,z)` is pure if its three
coordinates factor independently. -/
def IsSeparatedPure {p : ℕ} (F : ℕ → ℕ → ZMod p → ZMod p) : Prop :=
  ∃ u : ℕ → ZMod p, ∃ v : ℕ → ZMod p, ∃ w : ZMod p → ZMod p,
    ∀ m n z, F m n z = u m * v n * w z

theorem targetComponent_isSeparatedPure (N p : ℕ) :
    IsSeparatedPure (fun (m n : ℕ) (z : ZMod p) => targetComponent N p m n z) := by
  refine ⟨fun _ => 1, fun _ => 1, fun z => z ^ N, ?_⟩
  intro m n z
  simp [targetComponent]

/-- The slice of the incidence tensor at `(m,n)` vanishes on every `z : ZMod p`
exactly when `(m,n)` is in the Goldbach incidence `p = N - m*n`. -/
theorem incidenceTensor_slice_eq_zero_iff
    {N p m n : ℕ} (hp : p.Prime) (hpgt : N < 2 * p)
    (hmn1 : 1 ≤ m * n) (hmnlt : 2 * (m * n) < N) :
    (∀ z : ZMod p, incidenceTensor N p m n z = 0) ↔ p = N - m * n := by
  constructor
  · intro h
    exact (frobenius_typeII_iff (N := N) (p := p) (m := m) (n := n)
      hp hpgt hmn1 hmnlt).mp (fun z => (sub_eq_zero.mp (h z)).symm)
  · intro heq z
    exact sub_eq_zero.mpr ((frobenius_typeII_iff (N := N) (p := p) (m := m) (n := n)
      hp hpgt hmn1 hmnlt).mpr heq z).symm

/-- Equivalently, the slice at `(m,n)` is not identically zero exactly when
`p ≠ N - m*n`. -/
theorem incidenceTensor_slice_nonzero_iff
    {N p m n : ℕ} (hp : p.Prime) (hpgt : N < 2 * p)
    (hmn1 : 1 ≤ m * n) (hmnlt : 2 * (m * n) < N) :
    (∃ z : ZMod p, incidenceTensor N p m n z ≠ 0) ↔ p ≠ N - m * n := by
  constructor
  · rintro ⟨z, hz⟩ heq
    exact hz ((incidenceTensor_slice_eq_zero_iff (N := N) (p := p) (m := m) (n := n)
      hp hpgt hmn1 hmnlt).mpr heq z)
  · intro hne
    by_contra h
    have hall : ∀ z : ZMod p, incidenceTensor N p m n z = 0 := by
      intro z
      by_contra hz
      exact h ⟨z, hz⟩
    exact hne ((incidenceTensor_slice_eq_zero_iff (N := N) (p := p) (m := m) (n := n)
      hp hpgt hmn1 hmnlt).mp hall)

/-- The quotient root tensor entry
`Q_{N,p}(m,n,k) = (g^k)^(N-1-m*n)` in `ZMod p`, where `g` is a primitive
root of `F_p^×` and `k` enumerates the `p-1` roots of unity. -/
def rootQuotientTensor (N p : ℕ) (g : (ZMod p)ˣ) (m n k : ℕ) : ZMod p :=
  (((g ^ k : (ZMod p)ˣ) : ZMod p)) ^ (N - 1 - m * n)

/-- Contraction of the quotient root tensor over all `p-1` roots of unity,
`D_{N,p}(m,n) = (p-1)^(-1) Σ_k Q_{N,p}(m,n,k)`. -/
def rootAveragedDetector (N p : ℕ) (g : (ZMod p)ˣ) (m n : ℕ) : ZMod p :=
  ((p - 1 : ℕ) : ZMod p)⁻¹ *
    ∑ k ∈ Finset.range (p - 1), rootQuotientTensor N p g m n k

/-- Geometric-sum orthogonality for the `(p-1)`-st roots of unity in `ZMod p`. -/
theorem root_sum_pow_eq (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) (e : ℕ) :
    (∑ k ∈ Finset.range (p - 1),
      (((g ^ k : (ZMod p)ˣ) : ZMod p) ^ e)) =
      if (p - 1 ∣ e) then ((p - 1 : ℕ) : ZMod p) else 0 := by
  let w : ZMod p := ((g ^ e : (ZMod p)ˣ) : ZMod p)
  have hsum : (∑ k ∈ Finset.range (p - 1),
      (((g ^ k : (ZMod p)ˣ) : ZMod p) ^ e)) =
      ∑ k ∈ Finset.range (p - 1), w ^ k := by
    apply Finset.sum_congr rfl
    intro k _hk
    dsimp [w]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hgA : g ^ (p - 1) = 1 := by
    rw [← hg]
    exact pow_orderOf_eq_one g
  have hgA' : ((g : (ZMod p)ˣ) : ZMod p) ^ (p - 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val (a := g) (n := p - 1), hgA, Units.val_one]
  have hw_order : w ^ (p - 1) = 1 := by
    dsimp [w]
    rw [← pow_mul, mul_comm e (p - 1), pow_mul, hgA', one_pow]
  have hw_iff : w = 1 ↔ (p - 1) ∣ e := by
    constructor
    · intro hw
      have hge : g ^ e = 1 := by
        apply Units.ext
        simpa [w] using hw
      have hdvd : orderOf g ∣ e :=
        (orderOf_dvd_iff_pow_eq_one (x := g) (n := e)).mpr hge
      rwa [hg] at hdvd
    · intro hd
      have hd' : orderOf g ∣ e := by rwa [hg]
      have hge : g ^ e = 1 :=
        (orderOf_dvd_iff_pow_eq_one (x := g) (n := e)).mp hd'
      dsimp [w]
      simpa using congrArg (fun u : (ZMod p)ˣ => ((u : ZMod p))) hge
  rw [hsum]
  by_cases hd : (p - 1) ∣ e
  · rw [ite_eq_left hd]
    have hw : w = 1 := hw_iff.mpr hd
    simp [hw]
  · rw [ite_eq_right hd]
    have hw : w ≠ 1 := fun h => hd (hw_iff.mp h)
    rw [geom_sum_eq hw (p - 1), hw_order]
    simp

private lemma ZMod_p_sub_one_ne_zero (p : ℕ) [Fact p.Prime] :
    ((p - 1 : ℕ) : ZMod p) ≠ 0 := by
  have hp := Fact.out (p := p.Prime)
  have h1 : 0 < p - 1 := by have := hp.two_le; omega
  have h2 : p - 1 < p := by have := hp.one_lt; omega
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h1 h2

/-- The contracted quotient tensor is the exact fixed-target detector in the
Goldbach Type-II range: it equals `1` when `p = N - m*n` and `0` otherwise. -/
theorem rootAveragedDetector_eq_indicator
    {N p m n : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) (hpgt : N < 2 * p)
    (hmn1 : 1 ≤ m * n) (hmnlt : 2 * (m * n) < N) :
    rootAveragedDetector N p g m n = if p = N - m * n then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < N - 1 - m * n := by omega
  have hlt : N - 1 - m * n < 2 * (p - 1) := by
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have hdiv_iff : (p - 1) ∣ (N - 1 - m * n) ↔ p = N - m * n := by
    constructor
    · intro hd
      obtain ⟨k, hk⟩ := hd
      have hp1pos : 0 < p - 1 := by have := hp.two_le; omega
      have hkpos : 0 < k := by
        by_contra hk0
        have : k = 0 := Nat.eq_zero_of_not_pos hk0
        subst this
        simp at hk
        omega
      have hklt : k < 2 := by
        rw [hk] at hlt
        have hk2 : k * (p - 1) < 2 * (p - 1) := by
          rw [mul_comm k (p - 1)]
          exact hlt
        exact (Nat.mul_lt_mul_right hp1pos).mp hk2
      have hk1 : k = 1 := by omega
      rw [hk1] at hk
      simp at hk
      omega
    · intro heq
      have hexp : N - 1 - m * n = p - 1 := by omega
      rw [hexp]
  unfold rootAveragedDetector rootQuotientTensor
  rw [root_sum_pow_eq p g hg]
  have hp1_ne : ((p - 1 : ℕ) : ZMod p) ≠ 0 := ZMod_p_sub_one_ne_zero p
  by_cases heq : p = N - m * n
  · rw [ite_eq_left (hdiv_iff.mpr heq), ite_eq_left heq]
    exact inv_mul_cancel₀ hp1_ne
  · rw [ite_eq_right (mt hdiv_iff.mp heq), ite_eq_right heq]
    simp

/-! ## The separated `(m,n,z)` layout -/

/-- The three sites of the separated `(m,n,z)` layout for the Type-II
incidence tensor. -/
inductive IncidenceSite where
  | m | n | z
  deriving DecidableEq

open IncidenceSite

/-- A three-site layout on a product index type `A × B × Z`, keeping the
ATG layout laws (`rel`, `equivalence`, `separate`, `glue`). -/
structure IncidenceLayout (A B Z : Type) where
  rel : IncidenceSite → A × B × Z → A × B × Z → Prop
  equivalence (s : IncidenceSite) : Equivalence (rel s)
  separate : ∀ {x y : A × B × Z}, (∀ s, rel s x y) → x = y
  glue : ∀ (_a : A × B × Z) (f : IncidenceSite → A × B × Z),
    ∃ x, ∀ s, rel s x (f s)

/-- The canonical separated relation: each site reads exactly one coordinate
of the product `A × B × Z`. -/
def separatedRel (A B Z : Type) :
    IncidenceSite → A × B × Z → A × B × Z → Prop
  | .m, x, y => x.1 = y.1
  | .n, x, y => x.2.1 = y.2.1
  | .z, x, y => x.2.2 = y.2.2

@[simp] theorem separatedRel_m (A B Z : Type) (x y : A × B × Z) :
    separatedRel A B Z .m x y ↔ x.1 = y.1 := Iff.rfl

@[simp] theorem separatedRel_n (A B Z : Type) (x y : A × B × Z) :
    separatedRel A B Z .n x y ↔ x.2.1 = y.2.1 := Iff.rfl

@[simp] theorem separatedRel_z (A B Z : Type) (x y : A × B × Z) :
    separatedRel A B Z .z x y ↔ x.2.2 = y.2.2 := Iff.rfl

/-- The separated `(m,n,z)` layout on `A × B × Z`. -/
def separatedLayout (A B Z : Type) : IncidenceLayout A B Z where
  rel := separatedRel A B Z
  equivalence := by
    intro s
    cases s
    · exact ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩
    · exact ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩
    · exact ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩
  separate := by
    intro x y h
    exact Prod.ext (h .m) (Prod.ext (h .n) (h .z))
  glue := by
    intro a f
    refine ⟨((f .m).1, (f .n).2.1, (f .z).2.2), ?_⟩
    intro s
    cases s <;> simp [separatedRel]

/-- Site-locality for the separated layout: `At s f` means `f` depends only
on coordinate `s`. -/
def At {A B Z K : Type} (s : IncidenceSite) (f : A × B × Z → K) : Prop :=
  ∀ x y, separatedRel A B Z s x y → f x = f y

/-- Pure tensors for the separated layout: functions factoring into one
coordinate function per site. -/
def Pure {A B Z K : Type} [CommMonoid K] (T : A × B × Z → K) : Prop :=
  ∃ u : A → K, ∃ v : B → K, ∃ w : Z → K,
    ∀ x, T x = u x.1 * v x.2.1 * w x.2.2

theorem pure_iff_curried {A B Z K : Type} [CommMonoid K] (T : A × B × Z → K) :
    Pure T ↔ ∃ u : A → K, ∃ v : B → K, ∃ w : Z → K,
      ∀ (m : A) (n : B) (z : Z), T (m, n, z) = u m * v n * w z := by
  constructor
  · rintro ⟨u, v, w, h⟩
    exact ⟨u, v, w, fun m n z => h (m, n, z)⟩
  · rintro ⟨u, v, w, h⟩
    refine ⟨u, v, w, ?_⟩
    rintro ⟨m, n, z⟩
    exact h m n z

theorem at_m_iff {A B Z K : Type} [Nonempty B] [Nonempty Z]
    (f : A × B × Z → K) :
    At .m f ↔ ∃ u : A → K, ∀ x, f x = u x.1 := by
  constructor
  · intro hf
    refine ⟨fun a => f (a, Classical.arbitrary B, Classical.arbitrary Z), ?_⟩
    intro x
    exact hf x (x.1, Classical.arbitrary B, Classical.arbitrary Z) rfl
  · rintro ⟨u, hu⟩ x y h
    rw [hu x, hu y]
    exact congrArg u h

theorem at_n_iff {A B Z K : Type} [Nonempty A] [Nonempty Z]
    (f : A × B × Z → K) :
    At .n f ↔ ∃ v : B → K, ∀ x, f x = v x.2.1 := by
  constructor
  · intro hf
    refine ⟨fun b => f (Classical.arbitrary A, b, Classical.arbitrary Z), ?_⟩
    intro x
    exact hf x (Classical.arbitrary A, x.2.1, Classical.arbitrary Z) rfl
  · rintro ⟨v, hv⟩ x y h
    rw [hv x, hv y]
    exact congrArg v h

theorem at_z_iff {A B Z K : Type} [Nonempty A] [Nonempty B]
    (f : A × B × Z → K) :
    At .z f ↔ ∃ w : Z → K, ∀ x, f x = w x.2.2 := by
  constructor
  · intro hf
    refine ⟨fun z => f (Classical.arbitrary A, Classical.arbitrary B, z), ?_⟩
    intro x
    exact hf x (Classical.arbitrary A, Classical.arbitrary B, x.2.2) rfl
  · rintro ⟨w, hw⟩ x y h
    rw [hw x, hw y]
    exact congrArg w h

/-- Uncurried version of the Frobenius incidence tensor on the separated
index type `ℕ × ℕ × ZMod p`. -/
def incidenceTensorAt (N p : ℕ) (x : ℕ × ℕ × ZMod p) : ZMod p :=
  incidenceTensor N p x.1 x.2.1 x.2.2

/-- Uncurried version of the pure target component `z^N`. -/
def targetComponentAt (N p : ℕ) (x : ℕ × ℕ × ZMod p) : ZMod p :=
  targetComponent N p x.1 x.2.1 x.2.2

/-- Uncurried version of the Frobenius component `z^(m*n+1)`. -/
def frobeniusComponentAt (p : ℕ) (x : ℕ × ℕ × ZMod p) : ZMod p :=
  frobeniusComponent p x.1 x.2.1 x.2.2

theorem targetComponentAt_pure (N p : ℕ) :
    Pure (A := ℕ) (B := ℕ) (Z := ZMod p) (targetComponentAt N p) := by
  refine ⟨fun _ => 1, fun _ => 1, fun z => z ^ N, ?_⟩
  intro x
  simp [targetComponentAt, targetComponent]

theorem incidenceTensorAt_eq_sub (N p : ℕ) (x : ℕ × ℕ × ZMod p) :
    incidenceTensorAt N p x = frobeniusComponentAt p x - targetComponentAt N p x := rfl

/-- The Frobenius component is not pure on the separated `(m,n,z)` layout
when `p > 2`: the exponent `m*n+1` couples the `m` and `n` legs. -/
theorem frobeniusComponentAt_not_pure {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ¬ Pure (A := ℕ) (B := ℕ) (Z := ZMod p) (frobeniusComponentAt p) := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨u, v, w, h⟩
  -- Evaluate at z = 1 for (1,1) and (2,1).
  have h11 : u 1 * v 1 * w 1 = 1 := by
    have := h (1, 1, 1)
    simpa [frobeniusComponentAt, frobeniusComponent] using this.symm
  have h21 : u 2 * v 1 * w 1 = 1 := by
    have := h (2, 1, 1)
    simpa [frobeniusComponentAt, frobeniusComponent] using this.symm
  have hv1w1 : v 1 * w 1 ≠ 0 := by
    intro hzero
    have hprod : u 1 * (v 1 * w 1) = 1 := by simpa [mul_assoc] using h11
    rw [hzero, mul_zero] at hprod
    exact zero_ne_one hprod
  have hu : u 1 = u 2 := by
    have hEq : u 1 * (v 1 * w 1) = u 2 * (v 1 * w 1) := by
      calc
        u 1 * (v 1 * w 1) = u 1 * v 1 * w 1 := by ring
        _ = 1 := h11
        _ = u 2 * v 1 * w 1 := h21.symm
        _ = u 2 * (v 1 * w 1) := by ring
    exact mul_right_cancel₀ hv1w1 hEq
  -- Evaluate at z = -1: one exponent is even, the other odd.
  have hm1 : u 1 * v 1 * w (-1) = 1 := by
    have hh := h (1, 1, -1)
    have hpow : ((-1 : ZMod p) ^ (1 * 1 + 1)) = 1 := by norm_num
    simpa [frobeniusComponentAt, frobeniusComponent, hpow] using hh.symm
  have hm2 : u 2 * v 1 * w (-1) = -1 := by
    have hh := h (2, 1, -1)
    have hpow : ((-1 : ZMod p) ^ (2 * 1 + 1)) = -1 := by norm_num
    simpa [frobeniusComponentAt, frobeniusComponent, hpow] using hh.symm
  have hcontra : (1 : ZMod p) = -1 := by
    calc
      (1 : ZMod p) = u 1 * v 1 * w (-1) := hm1.symm
      _ = u 2 * v 1 * w (-1) := by rw [hu]
      _ = -1 := hm2
  have htwo : (2 : ZMod p) = 0 := by
    have h1 : (1 : ZMod p) + 1 = 0 := by
      have := congrArg (fun t : ZMod p => t + 1) hcontra
      simpa using this
    simpa [one_add_one_eq_two] using h1
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp htwo
  exact (Nat.not_dvd_of_pos_of_lt (by norm_num) hp2) hdvd


/-! ## Raw Type-II target and the bilinear ATG height/nonvanishing interface -/

/-- Truncated Möbius tail `Σ_{d | m, d > U} μ(d)` in `answer.md` and M251. -/
noncomputable def truncatedMoebius (U m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d : ℝ)

/-- The raw Type-II sum at cutoff `U` and target `N`:
`Σ_{m,n > U, mn < N/2} a_m Λ(n) Λ(N - mn)`. -/
noncomputable def rawTypeIIAt (U N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
    if U < m ∧ U < n ∧ 2 * (m * n) < N then
      truncatedMoebius U m * ArithmeticFunction.vonMangoldt n *
        ArithmeticFunction.vonMangoldt (N - m * n)
    else 0

/-- Raw Type-II sum with `answer.md` cutoff `U = floor(N^(1/5))`. -/
noncomputable def rawTypeII (N : ℕ) : ℝ :=
  rawTypeIIAt (⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊) N

/-- The raw Type-II little-o estimate `T_II(N) = o(N)` along even targets. -/
def RawTypeIILittleO : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    |rawTypeII N| ≤ ε * (N : ℝ)

/-- An abstract ATG height/nonvanishing system.  `signedPairing N X` is the
real signed contraction of the weighted incidence tensor `X`; it is not an
absolute-value majorant or a `K_N * Δ_N` bound.  `signed_height_gain` is the
missing bilinear ATG theorem: either tail of the signed pairing at scale
`ε * N` forces the ATG height of `X` to be at least `ε * N`. -/
structure ATGBilinearHeightSystem where
  Tensor : ℕ → Type
  height : ∀ N : ℕ, Tensor N → ℝ
  signedPairing : ∀ N : ℕ, Tensor N → ℝ
  height_nonneg : ∀ N X, 0 ≤ height N X
  signed_height_gain :
    ∀ (N : ℕ) (X : Tensor N) (ε : ℝ), 0 < ε →
      (ε * (N : ℝ) ≤ signedPairing N X ∨
        signedPairing N X ≤ -(ε * (N : ℝ))) →
      ε * (N : ℝ) ≤ height N X

/-- A precise interface witnessing the raw Type-II estimate through the
bilinear ATG height/nonvanishing system.  The witness tensor has signed
pairing exactly equal to `rawTypeII N` (so signs are retained); its ATG height
is bounded by a budget which is `o(N)`. -/
structure ATGTypeIIInterface where
  system : ATGBilinearHeightSystem
  witness : ∀ N : ℕ, system.Tensor N
  witness_pairing : ∀ N : ℕ, Even N →
    system.signedPairing N (witness N) = rawTypeII N
  heightBudget : ℕ → ℝ
  heightBudget_nonneg : ∀ N : ℕ, 0 ≤ heightBudget N
  witness_height_le : ∀ N : ℕ, Even N →
    system.height N (witness N) ≤ heightBudget N
  heightBudget_littleO :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      heightBudget N ≤ ε * (N : ℝ)

/-- The bilinear ATG height/nonvanishing interface implies `T_II(N) = o(N)`. -/
theorem rawTypeII_of_atgInterface (I : ATGTypeIIInterface) : RawTypeIILittleO := by
  intro ε hε
  obtain ⟨N₀, hbudget⟩ := I.heightBudget_littleO (ε / 2) (by positivity)
  refine ⟨max N₀ 1, ?_⟩
  intro N hN hEven
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
    exact_mod_cast (show 0 < N by omega)
  by_contra hnot
  have hge : ε * (N : ℝ) ≤ |rawTypeII N| := le_of_lt (lt_of_not_ge hnot)
  have hpair := I.witness_pairing N hEven
  have hgaincond :
      ε * (N : ℝ) ≤ I.system.signedPairing N (I.witness N) ∨
        I.system.signedPairing N (I.witness N) ≤ -(ε * (N : ℝ)) := by
    rw [hpair]
    rcases le_total 0 (rawTypeII N) with hpos | hneg
    · left
      rw [abs_of_nonneg hpos] at hge
      exact hge
    · right
      rw [abs_of_nonpos hneg] at hge
      linarith
  have hgain := I.system.signed_height_gain N (I.witness N) ε hε hgaincond
  have hupper := I.witness_height_le N hEven
  have hsmall : I.heightBudget N ≤ (ε / 2) * (N : ℝ) :=
    hbudget N (le_trans (le_max_left N₀ 1) hN) hEven
  have hhalf : (ε / 2) * (N : ℝ) < ε * (N : ℝ) := by nlinarith
  linarith


/-! ## Full-rank Vandermonde obstruction on the separated layout -/

/-- The geometric matrix `K_{m,n} = g^(m*n)` on the `r × r` block
`Fin r × Fin r` over `ZMod p`. -/
def geometricBlockMatrix (p r : ℕ) (g : (ZMod p)ˣ) :
    Matrix (Fin r) (Fin r) (ZMod p) :=
  Matrix.of fun i j => ((g : ZMod p) ^ (i.val * j.val))

theorem geometricBlockMatrix_eq_vandermonde (p r : ℕ) (g : (ZMod p)ˣ) :
    geometricBlockMatrix p r g =
      Matrix.vandermonde (fun i : Fin r => ((g ^ i.val : (ZMod p)ˣ) : ZMod p)) := by
  ext i j
  simp [geometricBlockMatrix, Matrix.vandermonde, Units.val_pow_eq_pow_val, pow_mul]

/-- For a generator `g` of `(ZMod p)ˣ` and any block size `r ≤ p - 1`, the
geometric matrix `K_{m,n} = g^(m*n)` is nonsingular.  This is the formal
full-rank Vandermonde obstruction to a bounded-rank/pure root-summand mask. -/
theorem geometricBlockMatrix_det_ne_zero
    {p r : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) (hr : r ≤ p - 1) :
    (geometricBlockMatrix p r g).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [geometricBlockMatrix_eq_vandermonde]
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j hij
  have hi : i.val < orderOf g := by omega
  have hj : j.val < orderOf g := by omega
  have hpow : g ^ i.val = g ^ j.val := by
    apply Units.ext
    simpa using hij
  have heq : i.val = j.val := pow_injOn_Iio_orderOf hi hj hpow
  exact Fin.ext heq


/-! ## Large tensor constructions -/

/-- Tensor power of a finite tensor: entries are products over a tuple of
indices.  This is the `Fin r → X` array form of the ATG `tpow`. -/
def tensorPower {X K : Type} [CommMonoid K] (T : X → K) (r : ℕ) :
    (Fin r → X) → K :=
  fun x => ∏ i, T (x i)

@[simp] theorem tensorPower_apply {X K : Type} [CommMonoid K]
    (T : X → K) (r : ℕ) (x : Fin r → X) :
    tensorPower T r x = ∏ i, T (x i) := rfl

theorem tensorPower_eq_zero_iff {X K : Type} [CommMonoidWithZero K] [Nontrivial K] [NoZeroDivisors K]
    (T : X → K) (r : ℕ) (x : Fin r → X) :
    tensorPower T r x = 0 ↔ ∃ i : Fin r, T (x i) = 0 := by
  simp [tensorPower, Finset.prod_eq_zero_iff]

/-- Pure tensors on a power of the separated three-site layout: the factor at
each of the `r` copies is a coordinate product over the three sites. -/
def PurePower {A B Z K : Type} [CommMonoid K] (r : ℕ)
    (T : (Fin r → A × B × Z) → K) : Prop :=
  ∃ U : (Fin r → A) → K, ∃ V : (Fin r → B) → K, ∃ W : (Fin r → Z) → K,
    ∀ x, T x =
      U (fun i => (x i).1) * V (fun i => (x i).2.1) * W (fun i => (x i).2.2)

theorem tensorPower_pure {A B Z K : Type} [CommMonoid K]
    {T : A × B × Z → K} (h : Pure T) (r : ℕ) :
    PurePower r (tensorPower T r) := by
  rcases h with ⟨u, v, w, hT⟩
  refine ⟨fun x => ∏ i, u (x i), fun x => ∏ i, v (x i),
    fun x => ∏ i, w (x i), ?_⟩
  intro x
  simp only [tensorPower_apply]
  calc
    (∏ i, T (x i)) = ∏ i, (u (x i).1 * v (x i).2.1 * w (x i).2.2) := by
      apply Finset.prod_congr rfl
      intro i _
      exact hT (x i)
    _ = (∏ i, u (x i).1) * (∏ i, v (x i).2.1) * (∏ i, w (x i).2.2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

/-- Large tensor power of the pointwise incidence tensor on the separated
`(m,n,z)` layout. -/
def largeIncidenceTensor (N p r : ℕ) :
    (Fin r → ℕ × ℕ × ZMod p) → ZMod p :=
  tensorPower (incidenceTensorAt N p) r

@[simp] theorem largeIncidenceTensor_apply (N p r : ℕ)
    (x : Fin r → ℕ × ℕ × ZMod p) :
    largeIncidenceTensor N p r x =
      ∏ i, incidenceTensorAt N p (x i) := rfl

theorem largeIncidenceTensor_eq_zero_iff {p : ℕ} (hp : p.Prime)
    (N r : ℕ) (x : Fin r → ℕ × ℕ × ZMod p) :
    largeIncidenceTensor N p r x = 0 ↔
      ∃ i : Fin r, incidenceTensorAt N p (x i) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  simpa [largeIncidenceTensor] using
    tensorPower_eq_zero_iff (incidenceTensorAt N p) r x

/-- Large tensor power of the pure `z^N` target leg. -/
def largeTargetTensor (N p r : ℕ) :
    (Fin r → ℕ × ℕ × ZMod p) → ZMod p :=
  tensorPower (targetComponentAt N p) r

theorem largeTargetTensor_pure (N p r : ℕ) :
    PurePower r (largeTargetTensor N p r) :=
  tensorPower_pure (targetComponentAt_pure N p) r

/-- Large tensor power of the non-pure Frobenius leg `z^(m*n+1)`. -/
def largeFrobeniusTensor (p r : ℕ) :
    (Fin r → ℕ × ℕ × ZMod p) → ZMod p :=
  tensorPower (frobeniusComponentAt p) r

/-- Large `(N+1)^2`-entry witness array for the raw Type-II sum. -/
noncomputable def largeTypeIIWitnessAt (U N : ℕ) :
    Fin (N + 1) × Fin (N + 1) → ℝ :=
  fun x =>
    if U < x.1.val ∧ U < x.2.val ∧ 2 * (x.1.val * x.2.val) < N then
      truncatedMoebius U x.1.val * ArithmeticFunction.vonMangoldt x.2.val *
        ArithmeticFunction.vonMangoldt (N - x.1.val * x.2.val)
    else 0

theorem sum_largeTypeIIWitnessAt (U N : ℕ) :
    (∑ x : Fin (N + 1) × Fin (N + 1), largeTypeIIWitnessAt U N x) =
      rawTypeIIAt U N := by
  simp only [largeTypeIIWitnessAt]
  rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range
    (fun m => ∑ y : Fin (N + 1),
      if U < m ∧ U < y.val ∧ 2 * (m * y.val) < N then
        truncatedMoebius U m * ArithmeticFunction.vonMangoldt y.val *
          ArithmeticFunction.vonMangoldt (N - m * y.val)
      else 0)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Fin.sum_univ_eq_sum_range
    (fun n => if U < m ∧ U < n ∧ 2 * (m * n) < N then
      truncatedMoebius U m * ArithmeticFunction.vonMangoldt n *
        ArithmeticFunction.vonMangoldt (N - m * n)
    else 0)]

noncomputable def largeTypeIIWitness (N : ℕ) :
    Fin (N + 1) × Fin (N + 1) → ℝ :=
  largeTypeIIWitnessAt (⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊) N

theorem sum_largeTypeIIWitness (N : ℕ) :
    (∑ x : Fin (N + 1) × Fin (N + 1), largeTypeIIWitness N x) = rawTypeII N :=
  sum_largeTypeIIWitnessAt _ N


/-- Candidate L1 tensor height on the large `(N+1)^2` Type-II witness grid. -/
noncomputable def largeTypeIIL1Height (N : ℕ)
    (T : Fin (N + 1) × Fin (N + 1) → ℝ) : ℝ :=
  ∑ x, |T x|

/-- The concrete large-grid bilinear system with L1 height and signed sum
pairing.  Its `signed_height_gain` is proved, while its height budget is the
absolute-channel cost. -/
noncomputable def largeTypeIISystem : ATGBilinearHeightSystem where
  Tensor N := Fin (N + 1) × Fin (N + 1) → ℝ
  height N T := largeTypeIIL1Height N T
  signedPairing N T := ∑ x, T x
  height_nonneg := by
    intro N T
    exact Finset.sum_nonneg fun x _ => abs_nonneg _
  signed_height_gain := by
    intro N X e he htail
    have hsumAbs : |∑ x, X x| ≤ ∑ x, |X x| := Finset.abs_sum_le_sum_abs _ _
    have heN_nonneg : 0 ≤ e * (N : ℝ) := by positivity
    have hge : e * (N : ℝ) ≤ |∑ x, X x| := by
      rcases htail with hpos | hneg
      · have hnonneg : 0 ≤ ∑ x, X x := le_trans heN_nonneg hpos
        rw [abs_of_nonneg hnonneg]
        exact hpos
      · have hnonpos : ∑ x, X x ≤ 0 := le_trans hneg (by linarith)
        rw [abs_of_nonpos hnonpos]
        linarith
    exact le_trans hge hsumAbs

theorem largeTypeIISystem_witness_pairing (N : ℕ) :
    largeTypeIISystem.signedPairing N (largeTypeIIWitness N) = rawTypeII N := by
  change (∑ x, largeTypeIIWitness N x) = rawTypeII N
  exact sum_largeTypeIIWitness N

/-- The height-budget assertion for the L1 large-grid system.  This is the
absolute-channel budget; M259 shows that the root/fibre scalar accounting is
not `o(N)` for this choice, so it is recorded as an open/blocked budget rather
than an instance of `ATGTypeIIInterface`. -/
def largeTypeIIL1BudgetLittleO : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    largeTypeIIL1Height N (largeTypeIIWitness N) ≤ e * (N : ℝ)

theorem rawTypeII_littleO_of_largeTypeIIL1Budget
    (h : largeTypeIIL1BudgetLittleO) : RawTypeIILittleO := by
  intro e he
  obtain ⟨N₀, hN₀⟩ := h e he
  refine ⟨N₀, ?_⟩
  intro N hN hEven
  have hsum := sum_largeTypeIIWitness N
  calc
    |rawTypeII N| = |∑ x, largeTypeIIWitness N x| := by rw [hsum]
    _ ≤ ∑ x, |largeTypeIIWitness N x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ e * (N : ℝ) := hN₀ N hN hEven


/-! ## Non-Archimedean / multiplicity-amplified incidence tensors -/

/-- Integral frobenius incidence tensor entry
`z^(m*n+1) - z^N` in `ℤ`. -/
def intIncidenceTensor (N _p m n : ℕ) (z : ℤ) : ℤ :=
  z ^ (m * n + 1) - z ^ N

/-- At an incidence `p = N - m*n`, every integral evaluation of the
Frobenius tensor is divisible by `p`. -/
theorem intIncidenceTensor_dvd_of_incidence
    {N p m n : ℕ} (hp : p.Prime) (heq : p = N - m * n)
    (hmn : m * n ≤ N) (z : ℤ) :
    (p : ℤ) ∣ intIncidenceTensor N p m n z := by
  have : Fact p.Prime := ⟨hp⟩
  have hN : N = p + m * n := by omega
  have hcast : (intIncidenceTensor N p m n z : ZMod p) = 0 := by
    simp only [intIncidenceTensor, Int.cast_sub, Int.cast_pow]
    rw [hN, Nat.add_comm p (m * n), pow_add, pow_add, ZMod.pow_card]
    ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (intIncidenceTensor N p m n z) p).mp hcast

/-- Multiplicity-amplified integral tensor: the `r`-fold tensor power of the
Frobenius incidence tensor. -/
def largeIntIncidenceTensor (N p m n r : ℕ) :
    (Fin r → ℤ) → ℤ :=
  tensorPower (intIncidenceTensor N p m n) r

/-- On an incidence, every entry of the `r`-fold large integral tensor carries
the non-Archimedean divisibility `p^r`. -/
theorem largeIntIncidenceTensor_dvd_pow
    {N p m n r : ℕ} (hp : p.Prime) (heq : p = N - m * n)
    (hmn : m * n ≤ N) (x : Fin r → ℤ) :
    ((p : ℤ) ^ r) ∣ largeIntIncidenceTensor N p m n r x := by
  unfold largeIntIncidenceTensor
  rw [tensorPower_apply]
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      ((p : ℤ)) ∣ intIncidenceTensor N p m n (x i) := by
    intro i _
    exact intIncidenceTensor_dvd_of_incidence hp heq hmn (x i)
  have hprod := Finset.prod_dvd_prod_of_dvd
    (s := (Finset.univ : Finset (Fin r))) (fun _ : Fin r => (p : ℤ))
    (fun i : Fin r => intIncidenceTensor N p m n (x i)) hf
  simpa [Finset.prod_const, Finset.card_univ] using hprod

/-- The local non-Archimedean log-height contribution `r log p` certified by
`p^r` divisibility. -/
noncomputable def padicLogHeight (p r : ℕ) : ℝ :=
  (r : ℝ) * Real.log (p : ℝ)

theorem padicLogHeight_nonneg (p r : ℕ) (hp : p.Prime) :
    0 ≤ padicLogHeight p r := by
  unfold padicLogHeight
  exact mul_nonneg (Nat.cast_nonneg r) (Real.log_nonneg (by exact_mod_cast hp.one_le))


/-- Archimedean log-size of a nonzero integral tensor entry. -/
noncomputable def intEntryArchHeight (n : ℤ) : ℝ :=
  Real.log (n.natAbs : ℝ)

/-- The non-Archimedean multiplicity lower bound `r log p` is bounded by the
archimedean log-size of any nonzero entry of the `r`-fold large integral
incidence tensor.  This is the local product-formula/height phenomenon in
tensor-power form. -/
theorem padicLogHeight_le_intEntryArchHeight
    {N p m n r : ℕ} (hp : p.Prime) (heq : p = N - m * n)
    (hmn : m * n ≤ N) (x : Fin r → ℤ)
    (hne : largeIntIncidenceTensor N p m n r x ≠ 0) :
    padicLogHeight p r ≤
      intEntryArchHeight (largeIntIncidenceTensor N p m n r x) := by
  let v : ℤ := largeIntIncidenceTensor N p m n r x
  have hdvd : ((p : ℤ) ^ r) ∣ v := by
    simpa [v] using largeIntIncidenceTensor_dvd_pow hp heq hmn x
  have hvpos : 0 < v.natAbs := Int.natAbs_pos.mpr hne
  have hpay : (p : ℤ) ^ r ≤ (v.natAbs : ℤ) := by
    have hnat : ((p : ℤ) ^ r) ∣ (v.natAbs : ℤ) := Int.dvd_natAbs.mpr hdvd
    exact Int.le_of_dvd (by exact_mod_cast hvpos) hnat
  have hreal : ((p : ℝ) ^ r) ≤ (v.natAbs : ℝ) := by
    exact_mod_cast hpay
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlog := Real.log_le_log (pow_pos hp_pos r) hreal
  have hleft : Real.log ((p : ℝ) ^ r) = padicLogHeight p r := by
    rw [Real.log_pow]
    rfl
  simpa [intEntryArchHeight, v, hleft] using hlog


/-! ## Tropical (log-sup) non-Archimedean height on weighted Type-II tensors -/

/-- Supremum of absolute entries of a finite nonempty real tensor. -/
noncomputable def tensorMaxAbs {X : Type} [Fintype X] [Nonempty X] (T : X → ℝ) : ℝ :=
  (Finset.univ : Finset X).sup' Finset.univ_nonempty (fun x => |T x|)

/-- Tropical log-sup height: `log ∥T∥_∞`.  Under tensor products it is additive
on the log scale, making it the basic non-Archimedean/tropical height model. -/
noncomputable def tropicalLogHeight {X : Type} [Fintype X] [Nonempty X]
    (T : X → ℝ) : ℝ :=
  Real.log (tensorMaxAbs T)

theorem tensorMaxAbs_apply_le {X : Type} [Fintype X] [Nonempty X]
    (T : X → ℝ) (x : X) : |T x| ≤ tensorMaxAbs T := by
  exact Finset.le_sup' (s := (Finset.univ : Finset X))
    (b := x) (f := fun y => |T y|) (Finset.mem_univ x)

theorem tensorMaxAbs_nonneg {X : Type} [Fintype X] [Nonempty X]
    (T : X → ℝ) : 0 ≤ tensorMaxAbs T := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact le_trans (abs_nonneg (T x)) (tensorMaxAbs_apply_le T x)

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (by simp)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (by simp))
    have hfi : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (by simp [hi])
    have hfgi : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (by simp [hi])
    have hgs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfi
    exact mul_le_mul (hfg a (by simp)) (ih hfi hfgi) hgs hga

theorem tensorMaxAbs_eq_of_forall {X : Type} [Fintype X] [Nonempty X]
    (T : X → ℝ) {c : ℝ}
    (hle : ∀ x, |T x| ≤ c) (hex : ∃ x, |T x| = c) :
    tensorMaxAbs T = c := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (by intro x _; exact hle x)
  · obtain ⟨x, hx⟩ := hex
    rw [← hx]
    exact tensorMaxAbs_apply_le T x

theorem tensorMaxAbs_tensorPower {X : Type} [Fintype X] [Nonempty X]
    (T : X → ℝ) (r : ℕ) :
    tensorMaxAbs (tensorPower T r) = (tensorMaxAbs T) ^ r := by
  let M := tensorMaxAbs T
  have hM : 0 ≤ M := tensorMaxAbs_nonneg T
  refine tensorMaxAbs_eq_of_forall (T := tensorPower T r) (c := M ^ r) ?_ ?_
  · intro x
    simp only [tensorPower_apply, Finset.abs_prod]
    calc
      ∏ i : Fin r, |T (x i)| ≤ ∏ _i : Fin r, M := by
        exact prod_le_prod_nonneg Finset.univ
          (by intro i _; exact abs_nonneg _)
          (by intro i _; exact tensorMaxAbs_apply_le T (x i))
      _ = M ^ r := by simp
  · obtain ⟨x₀, -, hx₀⟩ :=
      Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := X)) (fun x => |T x|)
    refine ⟨fun _ => x₀, ?_⟩
    simp only [tensorPower_apply, Finset.abs_prod]
    have hprod : (∏ _i : Fin r, |T x₀|) = |T x₀| ^ r := by simp
    rw [hprod]
    have hMx : M = |T x₀| := hx₀
    rw [← hMx]

theorem tropicalLogHeight_tensorPower {X : Type} [Fintype X] [Nonempty X]
    (T : X → ℝ) (r : ℕ) :
    tropicalLogHeight (tensorPower T r) = r * tropicalLogHeight T := by
  unfold tropicalLogHeight
  rw [tensorMaxAbs_tensorPower, Real.log_pow]

/-- The tropical height specialized to the large weighted Type-II witness grid. -/
noncomputable def weightedTypeIITropicalHeight (N : ℕ)
    (T : Fin (N + 1) × Fin (N + 1) → ℝ) : ℝ :=
  tropicalLogHeight T

/-- A single-copy tropical height cannot satisfy the signed height gain in the
M258.3.1 interface: constant `1` tensors have height `0` and arbitrarily large
signed sum on the large grid. -/
theorem tropical_signed_height_gain_fails (e : ℝ) (he : 0 < e) :
    ∃ (N : ℕ) (T : Fin (N + 1) × Fin (N + 1) → ℝ),
      (e * (N : ℝ) ≤ ∑ x, T x ∨ ∑ x, T x ≤ -(e * (N : ℝ))) ∧
        weightedTypeIITropicalHeight N T < e * (N : ℝ) := by
  -- choose N large enough that e ≤ N and N ≥ 1.
  obtain ⟨N, hN⟩ := exists_nat_gt e
  have hNpos : 0 < N := by
    by_contra h0
    have : N = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    simp only [Nat.cast_zero, lt_iff_not_ge] at hN
    linarith
  refine ⟨N, fun _ => 1, ?_, ?_⟩
  · left
    have hcard : (∑ _x : Fin (N + 1) × Fin (N + 1), (1 : ℝ)) =
        ((N + 1 : ℕ) ^ 2 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ]
      simp [Fintype.card_prod, pow_two]
    rw [hcard]
    have hNle : (N : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.le_succ N
    have hNposR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have heN : e * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by
      exact mul_le_mul_of_nonneg_right (le_of_lt hN) hNposR
    have hsq : (N : ℝ) * (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
      have hNle' : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
      nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) (N + 1)]
    nlinarith
  · unfold weightedTypeIITropicalHeight tropicalLogHeight tensorMaxAbs
    have hmax : (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).sup'
        Finset.univ_nonempty (fun x : Fin (N + 1) × Fin (N + 1) => |(fun _ => (1 : ℝ)) x|)
        = 1 := by
      have hle : ∀ x : Fin (N + 1) × Fin (N + 1),
          |(fun _ => (1 : ℝ)) x| ≤ 1 := by intro x; simp
      have hex : ∃ x : Fin (N + 1) × Fin (N + 1),
          |(fun _ => (1 : ℝ)) x| = 1 := by
        refine ⟨(0, 0), ?_⟩
        simp
      exact tensorMaxAbs_eq_of_forall (T := fun _ : Fin (N+1) × Fin (N+1) => (1 : ℝ))
        (c := 1) hle hex
    rw [hmax, Real.log_one]
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    nlinarith


/-! ## Combined non-Archimedean + tropical height on the weighted witness -/

theorem padicLogHeight_mul (p r k : ℕ) :
    padicLogHeight p (r * k) = (k : ℝ) * padicLogHeight p r := by
  unfold padicLogHeight
  push_cast
  ring

/-- Combined height: the M262 `p`-adic multiplicity height plus the M263
weighted tropical log-sup height. -/
noncomputable def combinedHeight {X : Type} [Fintype X] [Nonempty X]
    (p r : ℕ) (T : X → ℝ) : ℝ :=
  padicLogHeight p r + tropicalLogHeight T

/-- Tensor-power additivity of the combined height: the `p`-adic multiplicity
scales to `r*k` and the tropical height is multiplied by `k`. -/
theorem combinedHeight_tensorPower {X : Type} [Fintype X] [Nonempty X]
    (p r k : ℕ) (T : X → ℝ) :
    combinedHeight p (r * k) (tensorPower T k) =
      (k : ℝ) * combinedHeight p r T := by
  unfold combinedHeight
  rw [tropicalLogHeight_tensorPower, padicLogHeight_mul]
  ring

/-- Combined height evaluated on the weighted Type-II witness with `p`-adic
multiplicity parameter `r`. -/
noncomputable def combinedWeightedTypeIIHeight (p r N : ℕ) : ℝ :=
  combinedHeight p r (largeTypeIIWitness N)

/-- Multiplicity-amplified version of the weighted witness combined height. -/
theorem combinedWeightedTypeIIHeight_tensorPower (p r k N : ℕ) :
    combinedHeight p (r * k) (tensorPower (largeTypeIIWitness N) k) =
      (k : ℝ) * combinedWeightedTypeIIHeight p r N :=
  combinedHeight_tensorPower p r k (largeTypeIIWitness N)

/-- On an incidence, the combined lower bound adds the `p`-adic `r log p`
certificate to the tropical height of any weighted tensor `T`. -/
theorem combinedHeight_padic_lower_bound
    {N p m n r : ℕ} (hp : p.Prime) (heq : p = N - m * n)
    (hmn : m * n ≤ N) (x : Fin r → ℤ)
    (hne : largeIntIncidenceTensor N p m n r x ≠ 0)
    {X : Type} [Fintype X] [Nonempty X] (T : X → ℝ) :
    padicLogHeight p r + tropicalLogHeight T ≤
      intEntryArchHeight (largeIntIncidenceTensor N p m n r x) + tropicalLogHeight T := by
  have h := padicLogHeight_le_intEntryArchHeight hp heq hmn x hne
  linarith


/-- The integral non-Archimedean product-formula height:
`Σ_p v_p(z) log p` over the prime factors of `z`. -/
noncomputable def intPadicHeight (z : ℤ) : ℝ :=
  ∑ p ∈ z.natAbs.primeFactors,
    (padicValInt p z : ℝ) * Real.log (p : ℝ)

/-- Product-formula identity for a nonzero integer: the sum of its `p`-adic
multiplicity heights equals its archimedean log-size. -/
theorem intPadicHeight_eq_intEntryArchHeight (z : ℤ) (hz : z ≠ 0) :
    intPadicHeight z = intEntryArchHeight z := by
  unfold intPadicHeight intEntryArchHeight
  have hnat : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  rw [Real.log_nat_eq_sum_factorization z.natAbs]
  rw [Finsupp.sum]
  simp only [Nat.support_factorization]
  apply Finset.sum_congr rfl
  intro p hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hfac : z.natAbs.factorization p = padicValInt p z := by
    simp [padicValInt, Nat.factorization_def _ hpprime]
  rw [hfac]

/-- Product-formula identity on any nonzero entry of the large integral
incidence tensor. -/
theorem product_formula_largeIntIncidenceTensor
    {N p m n r : ℕ} (x : Fin r → ℤ)
    (hne : largeIntIncidenceTensor N p m n r x ≠ 0) :
    intPadicHeight (largeIntIncidenceTensor N p m n r x) =
      intEntryArchHeight (largeIntIncidenceTensor N p m n r x) :=
  intPadicHeight_eq_intEntryArchHeight _ hne

/-- At an incidence, the local `p`-adic multiplicity term is bounded by its
`p`-adic valuation and hence by the full product-formula height. -/
theorem padicLogHeight_le_intPadicHeight_incidence
    {N p m n r : ℕ} (hp : p.Prime) (heq : p = N - m * n)
    (hmn : m * n ≤ N) (x : Fin r → ℤ)
    (hne : largeIntIncidenceTensor N p m n r x ≠ 0) :
    padicLogHeight p r ≤
      intPadicHeight (largeIntIncidenceTensor N p m n r x) := by
  have : Fact p.Prime := ⟨hp⟩
  let v : ℤ := largeIntIncidenceTensor N p m n r x
  have hdvd : ((p : ℤ) ^ r) ∣ v := by
    simpa [v] using largeIntIncidenceTensor_dvd_pow hp heq hmn x
  have hne' : v ≠ 0 := by simpa [v] using hne
  have hvnat : v.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne'
  have hdvdNat : p ^ r ∣ v.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using h
  have hval : r ≤ padicValInt p v := by
    have := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hvnat).mp hdvdNat
    simpa [padicValInt] using this
  -- product formula reduces to the nonnegative sum of prime terms
  rw [intPadicHeight_eq_intEntryArchHeight v hne']
  exact padicLogHeight_le_intEntryArchHeight hp heq hmn x hne


/-! ## Multiplicity gain and product-formula degree budget -/

/-- Log-sup height is bounded by the logarithm of any degree bound for all entries. -/
theorem tropicalLogHeight_le_log_of_abs_le {X : Type} [Fintype X] [Nonempty X]
    (T : X → ℝ) {B : ℝ} (hB1 : 1 ≤ B) (habs : ∀ x, |T x| ≤ B) :
    tropicalLogHeight T ≤ Real.log B := by
  unfold tropicalLogHeight
  by_cases hzero : tensorMaxAbs T = 0
  · rw [hzero, Real.log_zero]
    exact Real.log_nonneg hB1
  · have hpos : 0 < tensorMaxAbs T :=
      lt_of_le_of_ne (tensorMaxAbs_nonneg T) (Ne.symm hzero)
    apply Real.log_le_log hpos
    exact Finset.sup'_le Finset.univ_nonempty _
      (by intro x _; exact habs x)

/-- Product-formula degree control: for a nonzero integer with `|z| ≤ B`,
the non-Archimedean product-formula height is bounded by `log B`. -/
theorem intPadicHeight_le_log_of_abs_le (z : ℤ) (hz : z ≠ 0)
    {B : ℝ} (habs : (z.natAbs : ℝ) ≤ B) :
    intPadicHeight z ≤ Real.log B := by
  rw [intPadicHeight_eq_intEntryArchHeight z hz]
  unfold intEntryArchHeight
  exact Real.log_le_log (by exact_mod_cast (Int.natAbs_pos.mpr hz)) habs

/-- Multiplicity gain: any tensor with positive combined height has a
tensor-power multiple whose combined height reaches `ε * N`. -/
theorem exists_tensorPower_combinedHeight_ge {X : Type} [Fintype X] [Nonempty X]
    (p r : ℕ) (T : X → ℝ) (hpos : 0 < combinedHeight p r T)
    (ε : ℝ) (N : ℕ) :
    ∃ k : ℕ, 0 < k ∧
      ε * (N : ℝ) ≤ combinedHeight p (r * k) (tensorPower T k) := by
  let h := combinedHeight p r T
  let k := Nat.ceil (ε * (N : ℝ) / h) + 1
  refine ⟨k, Nat.succ_pos _, ?_⟩
  rw [combinedHeight_tensorPower]
  have hk : ε * (N : ℝ) / h ≤ (k : ℝ) := by
    have hceil : ε * (N : ℝ) / h ≤ (Nat.ceil (ε * (N : ℝ) / h) : ℝ) := Nat.le_ceil _
    have hsucc : (Nat.ceil (ε * (N : ℝ) / h) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.le_succ (Nat.ceil (ε * (N : ℝ) / h))
    exact le_trans hceil hsucc
  have hmul : ε * (N : ℝ) ≤ (k : ℝ) * h := (div_le_iff₀ hpos).mp hk
  simpa [h, mul_comm] using hmul

/-- Degree-control budget: if all entries of a tensor family are bounded by
`B N` with `log (B N) = o(N)`, then its tropical height satisfies the
`o(N)` budget. -/
theorem tropicalLogHeight_budget_of_degree_control
    (T : ∀ N : ℕ, Fin (N + 1) × Fin (N + 1) → ℝ) (B : ℕ → ℝ)
    (hB1 : ∀ N, 1 ≤ B N)
    (hbound : ∀ N x, |T N x| ≤ B N)
    (hlog : ∀ e : ℝ, 0 < e → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      Real.log (B N) ≤ e * (N : ℝ)) :
    ∀ e : ℝ, 0 < e → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      tropicalLogHeight (T N) ≤ e * (N : ℝ) := by
  intro e he
  obtain ⟨N₀, hN₀⟩ := hlog e he
  refine ⟨N₀, ?_⟩
  intro N hN hEven
  exact (tropicalLogHeight_le_log_of_abs_le (T N) (hB1 N) (hbound N)).trans
    (hN₀ N hN hEven)

/-- Combined-height budget under product-formula degree control: if both the
`p`-adic incidence certificate and the weighted tropical part are bounded by
`log (B N)`, then the combined height is at most `2 log (B N)`. -/
theorem combinedHeight_budget_of_degree_control
    {N p m n r : ℕ} (hp : p.Prime) (heq : p = N - m * n)
    (hmn : m * n ≤ N) (x : Fin r → ℤ)
    (hne : largeIntIncidenceTensor N p m n r x ≠ 0)
    {X : Type} [Fintype X] [Nonempty X] (T : X → ℝ)
    {B : ℝ} (hB1 : 1 ≤ B)
    (habs : ∀ y, |T y| ≤ B)
    (hinc : (largeIntIncidenceTensor N p m n r x).natAbs ≤ B) :
    combinedHeight p r T ≤ 2 * Real.log B := by
  unfold combinedHeight
  have hp_bound : padicLogHeight p r ≤
      intEntryArchHeight (largeIntIncidenceTensor N p m n r x) :=
    padicLogHeight_le_intEntryArchHeight hp heq hmn x hne
  have harch_bound : intEntryArchHeight (largeIntIncidenceTensor N p m n r x) ≤
      Real.log B := by
    unfold intEntryArchHeight
    exact Real.log_le_log
      (by exact_mod_cast (Int.natAbs_pos.mpr hne)) (by exact_mod_cast hinc)
  have htrop : tropicalLogHeight T ≤ Real.log B :=
    tropicalLogHeight_le_log_of_abs_le T hB1 habs
  linarith


/-- Elementary absolute bound for the truncated Möbius weight. -/
lemma abs_truncatedMoebius_le (U m : ℕ) :
    |truncatedMoebius U m| ≤ (m : ℝ) := by
  unfold truncatedMoebius
  calc
    |∑ d ∈ m.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d : ℝ)|
        ≤ ∑ d ∈ m.divisors.filter (fun d => U < d),
            |(ArithmeticFunction.moebius d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ m.divisors.filter (fun d => U < d), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      have hμ : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 :=
        ArithmeticFunction.abs_moebius_le_one
      have hμR : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast hμ
      simpa using hμR
    _ = ((m.divisors.filter (fun d => U < d)).card : ℝ) := by simp
    _ ≤ (m : ℝ) := by
      have hcard : (m.divisors.filter (fun d => U < d)).card ≤ m :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (Nat.card_divisors_le_self m)
      exact_mod_cast hcard

private lemma vonMangoldt_le_log_of_le {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
  calc
    ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    _ ≤ Real.log (N : ℝ) := by
      apply Real.log_le_log (by exact_mod_cast hn1)
      exact_mod_cast hnN

/-- Coefficient degree bound for the large weighted Type-II witness. -/
lemma abs_largeTypeIIWitnessAt_le (U N : ℕ) (hN : 2 ≤ N)
    (x : Fin (N + 1) × Fin (N + 1)) :
    |largeTypeIIWitnessAt U N x| ≤
      (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 := by
  unfold largeTypeIIWitnessAt
  split_ifs with hcond
  · obtain ⟨hUm, hUn, h2mn⟩ := hcond
    have hm_pos : 1 ≤ x.1.val := by omega
    have hn_pos : 1 ≤ x.2.val := by omega
    have hm_le : x.1.val ≤ N := Nat.le_of_lt_succ x.1.isLt
    have hn_le : x.2.val ≤ N := Nat.le_of_lt_succ x.2.isLt
    have hp_pos : 1 ≤ N - x.1.val * x.2.val := by omega
    have hp_le : N - x.1.val * x.2.val ≤ N := Nat.sub_le _ _
    have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := by
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hlamn_nonneg := ArithmeticFunction.vonMangoldt_nonneg (n := x.2.val)
    have hlamp_nonneg := ArithmeticFunction.vonMangoldt_nonneg (n := N - x.1.val * x.2.val)
    have hlamn_le : ArithmeticFunction.vonMangoldt x.2.val ≤ Real.log (N : ℝ) + 1 := by
      have := vonMangoldt_le_log_of_le hn_pos hn_le (N := N)
      linarith
    have hlamp_le : ArithmeticFunction.vonMangoldt (N - x.1.val * x.2.val) ≤
        Real.log (N : ℝ) + 1 := by
      have := vonMangoldt_le_log_of_le hp_pos hp_le (N := N)
      linarith
    have hm_abs := abs_truncatedMoebius_le U x.1.val
    have hmR : (x.1.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_le
    have h1 : |truncatedMoebius U x.1.val| ≤ (N : ℝ) := hm_abs.trans hmR
    have h2 : |ArithmeticFunction.vonMangoldt x.2.val| ≤ Real.log (N : ℝ) + 1 := by
      rw [abs_of_nonneg hlamn_nonneg]; exact hlamn_le
    have h3 : |ArithmeticFunction.vonMangoldt (N - x.1.val * x.2.val)| ≤
        Real.log (N : ℝ) + 1 := by
      rw [abs_of_nonneg hlamp_nonneg]; exact hlamp_le
    have hlog1_nonneg : 0 ≤ Real.log (N : ℝ) + 1 := by linarith
    have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    change |truncatedMoebius U x.1.val * ArithmeticFunction.vonMangoldt x.2.val *
        ArithmeticFunction.vonMangoldt (N - x.1.val * x.2.val)| ≤
      (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2
    rw [abs_mul, abs_mul]
    calc
      |truncatedMoebius U x.1.val| * |ArithmeticFunction.vonMangoldt x.2.val| *
          |ArithmeticFunction.vonMangoldt (N - x.1.val * x.2.val)|
          ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) * (Real.log (N : ℝ) + 1) := by
        apply mul_le_mul
        · exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
        · exact h3
        · exact abs_nonneg _
        · exact mul_nonneg hN_nonneg hlog1_nonneg
      _ = (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 := by ring
  · simp only [abs_zero]
    exact mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _)

/-- Cube degree bound for the weighted Type-II witness. -/
lemma abs_largeTypeIIWitnessAt_le_cube (U N : ℕ) (hN : 2 ≤ N)
    (x : Fin (N + 1) × Fin (N + 1)) :
    |largeTypeIIWitnessAt U N x| ≤ (((N + 1 : ℕ) : ℝ)) ^ 3 := by
  have hbase := abs_largeTypeIIWitnessAt_le U N hN x
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) :=
    Real.log_le_self (Nat.cast_nonneg N)
  have hlog1_le : Real.log (N : ℝ) + 1 ≤ (N : ℝ) + 1 := by linarith
  have hlog1_nonneg : 0 ≤ Real.log (N : ℝ) + 1 := by
    have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    linarith
  have hsq : (Real.log (N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by
    exact pow_le_pow_left₀ hlog1_nonneg hlog1_le 2
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hstep : (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 ≤
      ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 := by
    calc
      (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2
          ≤ (N : ℝ) * ((N : ℝ) + 1) ^ 2 := by
            exact mul_le_mul_of_nonneg_left hsq hN_nonneg
      _ ≤ ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 := by
            exact mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ N from hN_nonneg])
              (sq_nonneg ((N : ℝ) + 1))
  have hcube : ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 = (((N + 1 : ℕ) : ℝ)) ^ 3 := by
    push_cast
    ring
  exact hbase.trans (hstep.trans_eq hcube)

/-- `3 log (N+1) = o(N)`. -/
lemma log_cube_budget (e : ℝ) (he : 0 < e) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      3 * Real.log (((N + 1 : ℕ) : ℝ)) ≤ e * (N : ℝ) := by
  let N₀ : ℕ := max 1 (Nat.ceil (72 / e ^ 2))
  refine ⟨N₀, ?_⟩
  intro N hN
  have hNge1 : (1 : ℕ) ≤ N := le_trans (le_max_left _ _) hN
  have hNge1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge1
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hNge1R
  have hceil_le : (Nat.ceil (72 / e ^ 2) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast le_trans (le_max_right 1 _) hN
  have hleceil : 72 / e ^ 2 ≤ (Nat.ceil (72 / e ^ 2) : ℝ) := Nat.le_ceil _
  have hNlarge : 72 / e ^ 2 ≤ (N : ℝ) := le_trans hleceil hceil_le
  have he2pos : 0 < e ^ 2 := sq_pos_of_pos he
  have h72 : (72 : ℝ) ≤ e ^ 2 * (N : ℝ) := by
    have := (div_le_iff₀ he2pos).mp hNlarge
    linarith
  have hsq36 : 36 * ((N : ℝ) + 1) ≤ (e * (N : ℝ)) ^ 2 := by
    nlinarith [h72, hNge1R, he2pos]
  have hlog_le_sqrt : Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := by
    have hx : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    have h := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 2)
    have hrpow : ((N : ℝ) + 1) ^ (1 / 2 : ℝ) = Real.sqrt ((N : ℝ) + 1) := by
      rw [← Real.sqrt_eq_rpow]
    rw [hrpow] at h
    norm_num at h
    linarith
  have h6 : 6 * Real.sqrt ((N : ℝ) + 1) ≤ e * (N : ℝ) := by
    have hsq : (6 * Real.sqrt ((N : ℝ) + 1)) ^ 2 ≤ (e * (N : ℝ)) ^ 2 := by
      have hsqrt_sq : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 :=
        Real.sq_sqrt (by positivity)
      nlinarith [hsqrt_sq, hsq36]
    exact le_of_sq_le_sq hsq (mul_nonneg he.le hNpos.le)
  have hcast : (((N + 1 : ℕ) : ℝ)) = (N : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  linarith

/-- Tropical height budget for the weighted Type-II witness, obtained from the
cube degree bound and product-formula/archimedean degree control. -/
theorem weightedTypeIITropicalHeight_budget (U : ℕ) :
    ∀ e : ℝ, 0 < e → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      weightedTypeIITropicalHeight N (largeTypeIIWitnessAt U N) ≤ e * (N : ℝ) := by
  refine tropicalLogHeight_budget_of_degree_control
    (T := fun N => largeTypeIIWitnessAt U N)
    (B := fun N => (((N + 1 : ℕ) : ℝ)) ^ 3) ?_ ?_ ?_
  · intro N
    have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hbase : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hbase 3]
  · intro N x
    by_cases hN : 2 ≤ N
    · exact abs_largeTypeIIWitnessAt_le_cube U N hN x
    · have hN01 : N = 0 ∨ N = 1 := by omega
      have hfalse : ¬ (U < x.1.val ∧ U < x.2.val ∧
          2 * (x.1.val * x.2.val) < N) := by
        rintro ⟨hU1, hU2, hlt⟩
        have hm : 0 < x.1.val := by omega
        have hn : 0 < x.2.val := by omega
        have hprod : 0 < x.1.val * x.2.val := Nat.mul_pos hm hn
        rcases hN01 with rfl | rfl <;> omega
      unfold largeTypeIIWitnessAt
      rw [ite_eq_right hfalse]
      simp only [abs_zero]
      have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      exact pow_nonneg (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ)) 3
  · intro e he
    obtain ⟨N₀, hN₀⟩ := log_cube_budget e he
    refine ⟨N₀, ?_⟩
    intro N hN hEven
    have hlogpow :
        Real.log ((((N + 1 : ℕ) : ℝ)) ^ 3) = 3 * Real.log (((N + 1 : ℕ) : ℝ)) := by
      rw [Real.log_pow]
      norm_num
    rw [hlogpow]
    exact hN₀ N hN


/-- Finite average bound: a large signed sum forces a large sup norm. -/
lemma abs_sum_le_card_mul_tensorMaxAbs {X : Type} [Fintype X] [Nonempty X]
    (T : X → ℝ) :
    |∑ x, T x| ≤ (Fintype.card X : ℝ) * tensorMaxAbs T := by
  calc
    |∑ x, T x| ≤ ∑ x, |T x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : X, tensorMaxAbs T := by
      apply Finset.sum_le_sum
      intro x _
      exact tensorMaxAbs_apply_le T x
    _ = (Fintype.card X : ℝ) * tensorMaxAbs T := by simp

/-- Bridge: a large signed raw Type-II pairing forces a positive base combined
height on the weighted witness (for a suitable `p`-adic multiplicity parameter
`r`). -/
theorem combinedWeightedTypeIIHeight_positive_of_large_rawTypeII
    {N : ℕ} (hN : 0 < N) {e : ℝ} (he : 0 < e)
    (hlarge : e * (N : ℝ) ≤ |rawTypeII N|)
    {p : ℕ} (hp : p.Prime) :
    ∃ r : ℕ, 0 < r ∧ 0 < combinedWeightedTypeIIHeight p r N := by
  let X := Fin (N + 1) × Fin (N + 1)
  let T : X → ℝ := largeTypeIIWitness N
  have hcardpos : (0 : ℝ) < (Fintype.card X : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum : (∑ x : X, T x) = rawTypeII N := sum_largeTypeIIWitness N
  have hmaxbound := abs_sum_le_card_mul_tensorMaxAbs T
  have hlarge_sum : e * (N : ℝ) ≤ |∑ x : X, T x| := by
    rw [hsum]
    exact hlarge
  have hprodpos : 0 < e * (N : ℝ) := by
    exact mul_pos he (by exact_mod_cast hN)
  have hmax_ge : e * (N : ℝ) / (Fintype.card X : ℝ) ≤ tensorMaxAbs T := by
    have h1 : e * (N : ℝ) ≤ (Fintype.card X : ℝ) * tensorMaxAbs T :=
      le_trans hlarge_sum hmaxbound
    have hcomm : (Fintype.card X : ℝ) * tensorMaxAbs T =
        tensorMaxAbs T * (Fintype.card X : ℝ) := mul_comm _ _
    rw [div_le_iff₀ hcardpos]
    linarith
  have hqpos : 0 < e * (N : ℝ) / (Fintype.card X : ℝ) := div_pos hprodpos hcardpos
  have htrop_lb : Real.log (e * (N : ℝ) / (Fintype.card X : ℝ)) ≤
      tropicalLogHeight T := by
    unfold tropicalLogHeight
    exact Real.log_le_log hqpos hmax_ge
  have hlogp_pos : 0 < Real.log (p : ℝ) := by
    exact Real.log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨r0, hr0⟩ := exists_nat_gt
    (-Real.log (e * (N : ℝ) / (Fintype.card X : ℝ)) / Real.log (p : ℝ))
  let r := max 1 r0
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left 1 r0)
  refine ⟨r, hrpos, ?_⟩
  unfold combinedWeightedTypeIIHeight combinedHeight
  have hr_gt : -Real.log (e * (N : ℝ) / (Fintype.card X : ℝ)) <
      (r : ℝ) * Real.log (p : ℝ) := by
    have hr0le : (r0 : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast le_max_right 1 r0
    have hdiv : -Real.log (e * (N : ℝ) / (Fintype.card X : ℝ)) / Real.log (p : ℝ)
        < (r0 : ℝ) := hr0
    have hmul := (div_lt_iff₀ hlogp_pos).mp hdiv
    have hle : (r0 : ℝ) * Real.log (p : ℝ) ≤ (r : ℝ) * Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_right hr0le hlogp_pos.le
    linarith
  have hpadic : padicLogHeight p r = (r : ℝ) * Real.log (p : ℝ) := rfl
  rw [hpadic]
  linarith

/-- Bridge plus multiplicity: a large signed Type-II pairing yields a tensor
power of the weighted witness whose combined height reaches any prescribed
scale `e2 * N`. -/
theorem large_rawTypeII_imp_amplified_combinedWeightedTypeIIHeight
    {N : ℕ} (hN : 0 < N) {e : ℝ} (he : 0 < e)
    (hlarge : e * (N : ℝ) ≤ |rawTypeII N|)
    {p : ℕ} (hp : p.Prime) {e2 : ℝ} (_he2 : 0 < e2) :
    ∃ r k : ℕ, 0 < r ∧ 0 < k ∧
      e2 * (N : ℝ) ≤
        combinedHeight p (r * k) (tensorPower (largeTypeIIWitness N) k) := by
  obtain ⟨r, hrpos, hpos⟩ :=
    combinedWeightedTypeIIHeight_positive_of_large_rawTypeII hN he hlarge hp
  have hpos' : 0 < combinedHeight p r (largeTypeIIWitness N) := by
    simpa [combinedWeightedTypeIIHeight] using hpos
  obtain ⟨k, hkpos, hle⟩ :=
    exists_tensorPower_combinedHeight_ge p r (largeTypeIIWitness N) hpos' e2 N
  exact ⟨r, k, hrpos, hkpos, hle⟩


/-! ## Signed pairing on tensor powers of the weighted Type-II witness -/

/-- Signed sum pairing on a finite real tensor. -/
noncomputable def tensorSignedPairing {X : Type} [Fintype X] (T : X → ℝ) : ℝ :=
  ∑ x, T x

/-- The signed pairing of the `k`-fold tensor power is the `k`-th power of
the base signed pairing. -/
theorem tensorSignedPairing_tensorPower {X : Type} [Fintype X]
    (T : X → ℝ) (k : ℕ) :
    tensorSignedPairing (tensorPower T k) = (tensorSignedPairing T) ^ k := by
  unfold tensorSignedPairing
  rw [Fintype.sum_pow]
  rfl

/-- Signed pairing of a tensor power of the weighted Type-II witness. -/
noncomputable def weightedTypeIISignedPairing (N k : ℕ) : ℝ :=
  tensorSignedPairing (tensorPower (largeTypeIIWitness N) k)

theorem weightedTypeIISignedPairing_eq_pow (N k : ℕ) :
    weightedTypeIISignedPairing N k = (rawTypeII N) ^ k := by
  unfold weightedTypeIISignedPairing
  rw [tensorSignedPairing_tensorPower]
  unfold tensorSignedPairing
  rw [sum_largeTypeIIWitness]

theorem weightedTypeIISignedPairing_one (N : ℕ) :
    weightedTypeIISignedPairing N 1 = rawTypeII N := by
  rw [weightedTypeIISignedPairing_eq_pow, pow_one]


/-! ## Single fixed witness and the uniform `o(N)` budget -/

noncomputable def fixedTypeIICombinedRaw (N : ℕ) : ℝ :=
  combinedWeightedTypeIIHeight 2 2 N

/-- Single fixed nonnegative weight height on the `(N+1)^2` weighted witness. -/
noncomputable def fixedTypeIIHeight (N : ℕ) : ℝ :=
  if Even N then max 0 (fixedTypeIICombinedRaw N) else 0

/-- Signed pairing of the fixed witness (zero on odd target grids). -/
noncomputable def fixedTypeIISignedPairing (N : ℕ) : ℝ :=
  if Even N then rawTypeII N else 0

/-- The fixed combined weight height has a uniform `o(N)` budget. -/
theorem fixedCombinedTypeIIHeight_budget :
    ∀ e : ℝ, 0 < e → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      fixedTypeIICombinedRaw N ≤ e * (N : ℝ) := by
  intro e he
  obtain ⟨N0c, hN0c⟩ := log_cube_budget (e / 2) (by positivity)
  obtain ⟨N0a, hN0a⟩ := exists_nat_gt (4 * Real.log 2 / e)
  refine ⟨max (max N0c N0a) 2, ?_⟩
  intro N hN _hEven
  have hNge2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hinner : max N0c N0a ≤ N := le_trans (le_max_left _ _) hN
  have hNgec : N0c ≤ N := le_trans (le_max_left _ _) hinner
  have hNgea : N0a ≤ N := le_trans (le_max_right _ _) hinner
  have hbudget3 := hN0c N hNgec
  have hconst : 2 * Real.log (2 : ℝ) ≤ (e / 2) * (N : ℝ) := by
    have hNgeaR : (N0a : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNgea
    have hlt : 4 * Real.log (2 : ℝ) / e < (N : ℝ) := lt_of_lt_of_le hN0a hNgeaR
    have hle : 4 * Real.log (2 : ℝ) / e ≤ (N : ℝ) := le_of_lt hlt
    have hmul := (div_le_iff₀ he).mp hle
    nlinarith
  have hcube : ∀ x : Fin (N + 1) × Fin (N + 1),
      |largeTypeIIWitness N x| ≤ (((N + 1 : ℕ) : ℝ)) ^ 3 := by
    intro x
    exact abs_largeTypeIIWitnessAt_le_cube (⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊) N hNge2 x
  have hbase1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hB1 : (1 : ℝ) ≤ (((N + 1 : ℕ) : ℝ)) ^ 3 := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hbase1 3]
  have htrop : tropicalLogHeight (largeTypeIIWitness N) ≤
      Real.log ((((N + 1 : ℕ) : ℝ)) ^ 3) :=
    tropicalLogHeight_le_log_of_abs_le _ hB1 hcube
  have hlogpow : Real.log ((((N + 1 : ℕ) : ℝ)) ^ 3) =
      3 * Real.log (((N + 1 : ℕ) : ℝ)) := by
    rw [Real.log_pow]
    norm_num
  unfold fixedTypeIICombinedRaw combinedWeightedTypeIIHeight combinedHeight
  have hpad : padicLogHeight 2 2 = 2 * Real.log (2 : ℝ) := by
    unfold padicLogHeight
    norm_num
  rw [hpad]
  nlinarith [htrop, hlogpow, hbudget3, hconst]

theorem fixedTypeIIHeight_budget :
    ∀ e : ℝ, 0 < e → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      fixedTypeIIHeight N ≤ e * (N : ℝ) := by
  intro e he
  obtain ⟨N0, hN0⟩ := fixedCombinedTypeIIHeight_budget e he
  refine ⟨max N0 2, ?_⟩
  intro N hN hEven
  have hN0le : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hcomb := hN0 N hN0le hEven
  unfold fixedTypeIIHeight
  rw [ite_eq_left hEven]
  exact max_le (mul_nonneg he.le (Nat.cast_nonneg N)) hcomb

/-- The exact fixed-witness signed height-gain condition suggested by M267.
It is refuted at `N=24` by `not_fixedTypeIIHeightGain` below. -/
def FixedTypeIIHeightGain : Prop :=
  ∀ (N : ℕ) (e : ℝ), 0 < e → Even N →
    e * (N : ℝ) ≤ |rawTypeII N| →
      e * (N : ℝ) ≤ fixedTypeIIHeight N

noncomputable def fixedTypeIISystem (hGain : FixedTypeIIHeightGain) :
    ATGBilinearHeightSystem where
  Tensor N := Unit
  height N _ := fixedTypeIIHeight N
  signedPairing N _ := fixedTypeIISignedPairing N
  height_nonneg := by
    intro N
    unfold fixedTypeIIHeight
    split_ifs <;> simp
  signed_height_gain := by
    intro N X e he htail
    unfold fixedTypeIISignedPairing at htail
    by_cases hEven : Even N
    · rw [ite_eq_left hEven] at htail
      have hlarge : e * (N : ℝ) ≤ |rawTypeII N| := by
        have heN_nonneg : 0 ≤ e * (N : ℝ) := by positivity
        rcases htail with h1 | h2
        · have hnonneg : 0 ≤ rawTypeII N := le_trans heN_nonneg h1
          rw [abs_of_nonneg hnonneg]
          exact h1
        · have hnonpos : rawTypeII N ≤ 0 := le_trans h2 (by linarith)
          rw [abs_of_nonpos hnonpos]
          linarith
      have hg := hGain N e he hEven hlarge
      simpa [fixedTypeIIHeight, hEven] using hg
    · rw [ite_eq_right hEven] at htail
      have heN_nonneg : 0 ≤ e * (N : ℝ) := by positivity
      have hzero : e * (N : ℝ) ≤ 0 := by
        rcases htail with h1 | h2
        · exact h1
        · linarith
      simpa [fixedTypeIIHeight, hEven] using hzero

noncomputable def atgTypeIIInterface_of_fixedGain (hGain : FixedTypeIIHeightGain) :
    ATGTypeIIInterface where
  system := fixedTypeIISystem hGain
  witness := fun _ => ()
  witness_pairing := by
    intro N hEven
    change fixedTypeIISignedPairing N = rawTypeII N
    unfold fixedTypeIISignedPairing
    rw [ite_eq_left hEven]
  heightBudget := fun N => fixedTypeIIHeight N
  heightBudget_nonneg := by
    intro N
    unfold fixedTypeIIHeight
    split_ifs <;> simp
  witness_height_le := by
    intro N _hEven
    exact le_rfl
  heightBudget_littleO := by
    intro e he
    exact fixedTypeIIHeight_budget e he

theorem rawTypeII_littleO_of_fixedGain (hGain : FixedTypeIIHeightGain) :
    RawTypeIILittleO :=
  rawTypeII_of_atgInterface (atgTypeIIInterface_of_fixedGain hGain)

lemma cutoff_twentyFour : ⌊(24 : ℝ) ^ (1 / 5 : ℝ)⌋₊ = 1 := by
  have hlog : Real.log 24 < 5 * Real.log 2 := by
    calc
      Real.log 24 < Real.log 32 := Real.log_lt_log (by norm_num) (by norm_num)
      _ = Real.log ((2 : ℝ) ^ 5) := by norm_num
      _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hlt : (24 : ℝ) ^ (1 / 5 : ℝ) < 2 := by
    rw [Real.rpow_lt_iff_lt_log (by norm_num) (by norm_num)]
    linarith
  apply (Nat.floor_eq_iff (Real.rpow_nonneg (by norm_num) _)).mpr
  constructor
  · exact Real.one_le_rpow (by norm_num) (by norm_num)
  · convert hlt using 1
    norm_num

lemma truncatedMoebius_one_two : truncatedMoebius 1 2 = -1 := by
  unfold truncatedMoebius
  rw [show (2 : ℕ).divisors.filter (fun d => 1 < d) = {2} by decide]
  simp [ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 2)]

lemma truncatedMoebius_one_four : truncatedMoebius 1 4 = -1 := by
  unfold truncatedMoebius
  rw [show (4 : ℕ).divisors.filter (fun d => 1 < d) = {2, 4} by decide]
  have hμ4Z : ArithmeticFunction.moebius 4 = 0 := by
    rw [show 4 = 2 ^ 2 by norm_num]
    rw [ArithmeticFunction.moebius_apply_prime_pow
      (by norm_num : Nat.Prime 2) (by norm_num : 2 ≠ 0)]
    norm_num
  have hμ4 : (ArithmeticFunction.moebius 4 : ℝ) = 0 := by exact_mod_cast hμ4Z
  norm_num [ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 2), hμ4]

lemma vonMangoldt_two : ArithmeticFunction.vonMangoldt 2 = Real.log 2 :=
  ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)

lemma vonMangoldt_three : ArithmeticFunction.vonMangoldt 3 = Real.log 3 :=
  ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)

lemma vonMangoldt_five : ArithmeticFunction.vonMangoldt 5 = Real.log 5 :=
  ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)

lemma vonMangoldt_four : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
  rw [show 4 = 2 ^ 2 by norm_num,
    ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : 2 ≠ 0), vonMangoldt_two]

lemma vonMangoldt_sixteen : ArithmeticFunction.vonMangoldt 16 = Real.log 2 := by
  rw [show 16 = 2 ^ 4 by norm_num,
    ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : 4 ≠ 0), vonMangoldt_two]

lemma vonMangoldt_twelve : ArithmeticFunction.vonMangoldt 12 = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, isPrimePow_iff_card_primeFactors_eq_one]
  norm_num [Nat.primeFactors, Nat.primeFactorsList, Nat.minFac]

lemma vonMangoldt_fourteen : ArithmeticFunction.vonMangoldt 14 = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, isPrimePow_iff_card_primeFactors_eq_one]
  norm_num [Nat.primeFactors, Nat.primeFactorsList, Nat.minFac]

lemma vonMangoldt_fifteen : ArithmeticFunction.vonMangoldt 15 = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, isPrimePow_iff_card_primeFactors_eq_one]
  norm_num [Nat.primeFactors, Nat.primeFactorsList, Nat.minFac]

lemma vonMangoldt_eighteen : ArithmeticFunction.vonMangoldt 18 = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, isPrimePow_iff_card_primeFactors_eq_one]
  norm_num [Nat.primeFactors, Nat.primeFactorsList, Nat.minFac]

lemma vonMangoldt_twenty : ArithmeticFunction.vonMangoldt 20 = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, isPrimePow_iff_card_primeFactors_eq_one]
  norm_num [Nat.primeFactors, Nat.primeFactorsList, Nat.minFac]

lemma rawTypeII_twentyFour :
    rawTypeII 24 = -2 * (Real.log 2) ^ 2 := by
  rw [rawTypeII]
  change rawTypeIIAt (⌊(24 : ℝ) ^ (1 / 5 : ℝ)⌋₊) 24 = _
  rw [cutoff_twentyFour, rawTypeIIAt]
  let f : ℕ → ℕ → ℝ := fun m n =>
    if 1 < m ∧ 1 < n ∧ 2 * (m * n) < 24 then
      truncatedMoebius 1 m * ArithmeticFunction.vonMangoldt n *
        ArithmeticFunction.vonMangoldt (24 - m * n)
    else 0
  change (∑ m ∈ Finset.range 25, ∑ n ∈ Finset.range 25, f m n) = _
  calc
    _ = ∑ m ∈ Finset.range 6, ∑ n ∈ Finset.range 25, f m n := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (by norm_num : 6 ≤ 25))
      intro m hm hmn
      apply Finset.sum_eq_zero
      intro n hn
      have hm6 : 6 ≤ m := by simp only [Finset.mem_range] at hmn; omega
      unfold f
      split_ifs with h
      · have hn2 : 2 ≤ n := by omega
        have hmul : 2 * (m * 2) ≤ 2 * (m * n) := by
          simpa [mul_assoc] using Nat.mul_le_mul_left (2 * m) hn2
        omega
      · rfl
    _ = ∑ m ∈ Finset.range 6, ∑ n ∈ Finset.range 6, f m n := by
      apply Finset.sum_congr rfl
      intro m hm
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (by norm_num : 6 ≤ 25))
      intro n hn hnn
      have hn6 : 6 ≤ n := by simp only [Finset.mem_range] at hnn; omega
      unfold f
      split_ifs with h
      · have hm2 : 2 ≤ m := by omega
        have hmul : 2 * (m * 6) ≤ 2 * (m * n) := by
          simpa [mul_assoc] using Nat.mul_le_mul_left (2 * m) hn6
        omega
      · rfl
    _ = _ := by
      norm_num [f, Finset.sum_range_succ, vonMangoldt_two, vonMangoldt_three,
        vonMangoldt_four, vonMangoldt_five, vonMangoldt_twelve, vonMangoldt_fourteen,
        vonMangoldt_fifteen, vonMangoldt_sixteen, vonMangoldt_eighteen, vonMangoldt_twenty,
        truncatedMoebius_one_two, truncatedMoebius_one_four]
      ring

lemma tensorMaxAbs_largeTypeIIWitness_twentyFour :
    tensorMaxAbs (largeTypeIIWitness 24) = (Real.log 2) ^ 2 := by
  apply tensorMaxAbs_eq_of_forall
  · intro x
    have hx : largeTypeIIWitness 24 x =
        if 1 < x.1.val ∧ 1 < x.2.val ∧ 2 * (x.1.val * x.2.val) < 24 then
          truncatedMoebius 1 x.1.val * ArithmeticFunction.vonMangoldt x.2.val *
            ArithmeticFunction.vonMangoldt (24 - x.1.val * x.2.val)
        else 0 := by
      change largeTypeIIWitnessAt (⌊(24 : ℝ) ^ (1 / 5 : ℝ)⌋₊) 24 x = _
      rw [cutoff_twentyFour]
      rfl
    rw [hx]
    split_ifs with h
    · have hm2 : 2 ≤ x.1.val := by omega
      have hn2 : 2 ≤ x.2.val := by omega
      have hmulm : 2 * (x.1.val * 2) ≤ 2 * (x.1.val * x.2.val) := by
        simpa [mul_assoc] using Nat.mul_le_mul_left (2 * x.1.val) hn2
      have hmuln : 2 * (x.2.val * 2) ≤ 2 * (x.1.val * x.2.val) := by
        have hh := Nat.mul_le_mul_right (2 * x.2.val) hm2
        nlinarith
      have hm6 : x.1.val < 6 := by omega
      have hn6 : x.2.val < 6 := by omega
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      interval_cases hm : x.1.val <;> interval_cases hn : x.2.val <;> norm_num at h <;>
        norm_num [vonMangoldt_two, vonMangoldt_three, vonMangoldt_four, vonMangoldt_five,
          vonMangoldt_twelve, vonMangoldt_fourteen, vonMangoldt_fifteen, vonMangoldt_sixteen,
          vonMangoldt_eighteen, vonMangoldt_twenty, truncatedMoebius_one_two,
          truncatedMoebius_one_four, abs_of_nonneg hlog2.le,
          abs_of_nonneg (sq_nonneg (Real.log 2))] <;> nlinarith [sq_nonneg (Real.log 2)]
    · simp only [abs_zero]
      exact sq_nonneg _
  · refine ⟨(⟨2, by norm_num⟩, ⟨4, by norm_num⟩), ?_⟩
    change |largeTypeIIWitnessAt (⌊(24 : ℝ) ^ (1 / 5 : ℝ)⌋₊) 24
      (⟨2, by norm_num⟩, ⟨4, by norm_num⟩)| = _
    rw [cutoff_twentyFour]
    norm_num [largeTypeIIWitnessAt, vonMangoldt_four, vonMangoldt_sixteen,
      truncatedMoebius_one_two, abs_of_nonneg (sq_nonneg (Real.log 2))]
    ring

/-- The exact M269 fixed height-gain condition is false already at `N=24`. -/
theorem not_fixedTypeIIHeightGain : ¬ FixedTypeIIHeightGain := by
  have hlog2pos : 0 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hraw_lower : (3 : ℝ) / 4 < 2 * (Real.log 2) ^ 2 := by
    nlinarith [Real.log_two_gt_d9]
  have hsq_upper : (Real.log 2) ^ 2 < (1 : ℝ) / 2 := by
    nlinarith [Real.log_two_lt_d9]
  have hlog_sq : Real.log ((Real.log 2) ^ 2) < -Real.log 2 := by
    calc
      Real.log ((Real.log 2) ^ 2) < Real.log ((1 : ℝ) / 2) :=
        Real.log_lt_log (sq_pos_of_pos hlog2pos) hsq_upper
      _ = -Real.log 2 := by
        rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hcombined : fixedTypeIICombinedRaw 24 < (3 : ℝ) / 4 := by
    unfold fixedTypeIICombinedRaw combinedWeightedTypeIIHeight combinedHeight
    rw [show padicLogHeight 2 2 = 2 * Real.log 2 by unfold padicLogHeight; norm_num]
    unfold tropicalLogHeight
    rw [tensorMaxAbs_largeTypeIIWitness_twentyFour]
    linarith [Real.log_two_lt_d9]
  have hheight : fixedTypeIIHeight 24 < (3 : ℝ) / 4 := by
    unfold fixedTypeIIHeight
    rw [ite_eq_left (by decide : Even 24)]
    exact max_lt (by norm_num) hcombined
  have habs : |rawTypeII 24| = 2 * (Real.log 2) ^ 2 := by
    rw [rawTypeII_twentyFour, abs_of_nonpos]
    · ring
    · nlinarith [sq_nonneg (Real.log 2)]
  have hlarge : (1 / 32 : ℝ) * (24 : ℝ) ≤ |rawTypeII 24| := by
    rw [habs]
    norm_num
    exact hraw_lower.le
  intro hGain
  have hg := hGain 24 (1 / 32 : ℝ) (by norm_num) (by decide) hlarge
  have hfalse : ¬ ((3 : ℝ) / 4 ≤ fixedTypeIIHeight 24) := not_le_of_gt hheight
  apply hfalse
  convert hg using 1
  norm_num

/-- A genuine incidence-multiplicity gain and a strictly smaller Archimedean
height budget cannot coexist on the same nonzero integral incidence entry. -/
theorem actual_incidence_gain_budget_conflict
    {N p m n r : ℕ} (hp : p.Prime) (heq : p = N - m * n)
    (hmn : m * n ≤ N) (x : Fin r → ℤ)
    (hne : largeIntIncidenceTensor N p m n r x ≠ 0)
    {e δ : ℝ} (hN : 0 < N)
    (hgain : e * (N : ℝ) ≤ padicLogHeight p r)
    (hbudget : intEntryArchHeight (largeIntIncidenceTensor N p m n r x) ≤
      δ * (N : ℝ))
    (hδ : δ < e) : False := by
  have hlocal := padicLogHeight_le_intEntryArchHeight hp heq hmn x hne
  have hchain : e * (N : ℝ) ≤ δ * (N : ℝ) :=
    hgain.trans (hlocal.trans hbudget)
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have heδ : e ≤ δ := le_of_mul_le_mul_right hchain hNR
  linarith


/-! ## M272: Bombieri-style Frobenius auxiliary-power certificate for Type II -/

/-- Pointwise `r`-th power of an integral tensor.  This is the algebraic
shape of an auxiliary tensor that is already an `r`-th power, as in
Bombieri's Stepanov argument. -/
def pointwisePowerTensor {X : Type} (B : X → ℤ) (r : ℕ) : X → ℤ :=
  fun x => (B x) ^ r

/-- A tensor is already an `r`-th power entrywise. -/
def IsPointwiseRthPower {X : Type} (A : X → ℤ) (r : ℕ) : Prop :=
  ∃ B : X → ℤ, A = pointwisePowerTensor B r

/-- Every prime dividing a base entry contributes full `r`-fold
multiplicity to the pointwise `r`-th power, with no repeated tensor product. -/
theorem pointwisePowerTensor_dvd_pow {X : Type} {p r : ℕ} {B : X → ℤ}
    {x : X} (h : (p : ℤ) ∣ B x) :
    ((p : ℤ) ^ r) ∣ pointwisePowerTensor B r x := by
  unfold pointwisePowerTensor
  exact pow_dvd_pow_of_dvd h r

/-- Frobenius congruence at the auxiliary prime: if the exponent is a
positive power of `q`, then `z^(q^k) = z` in `ZMod q`. -/
theorem zmod_pow_prime_pow_eq_self {q : ℕ} (hq : q.Prime) (z : ZMod q)
    {k : ℕ} (hk : 1 ≤ k) : z ^ (q ^ k) = z := by
  have : Fact q.Prime := ⟨hq⟩
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
          rw [pow_succ, pow_mul, ih (Nat.succ_pos m)]
          exact ZMod.pow_card z

/-- Frobenius is additive on finite sums for a positive power of the
auxiliary prime `q`. -/
theorem zmod_sum_pow_prime_pow_eq_sum
    {ι : Type} {q : ℕ} (hq : q.Prime) (s : Finset ι) (f : ι → ZMod q)
    (k : ℕ) :
    (∑ i ∈ s, f i) ^ (q ^ k) = ∑ i ∈ s, (f i) ^ (q ^ k) := by
  have : Fact q.Prime := ⟨hq⟩
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]

/-- Fixed-residue lift rows `y_v = q*v + c`: all rows are congruent to the
fixed auxiliary residue `c` modulo `q`. -/
def fixedResidueRow (q : ℕ) (c : ℤ) (v : Fin q) : ℤ :=
  (q : ℤ) * (v.val : ℤ) + c

/-- After fixing the residue `c` modulo the auxiliary prime `q`, the `q`
lifted rows are distinct over `ℚ`, so their Vandermonde determinant is
nonzero. -/
theorem fixedResidueVandermonde_det_ne_zero
    {q : ℕ} (hq : q.Prime) (c : ℤ) :
    (Matrix.vandermonde (fun v : Fin q =>
      ((fixedResidueRow q c v : ℤ) : ℚ))).det ≠ 0 := by
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j hij
  have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
  have hcast : (q : ℚ) * (i.val : ℚ) + (c : ℚ) =
      (q : ℚ) * (j.val : ℚ) + (c : ℚ) := by
    simpa [fixedResidueRow] using hij
  have hval : (i.val : ℚ) = (j.val : ℚ) := by nlinarith
  have hvalN : i.val = j.val := by exact_mod_cast hval
  exact Fin.ext hvalN

/-- The same fixed-residue Vandermonde determinant collapses to zero modulo
the auxiliary prime `q`, because all rows reduce to the single residue `c`. -/
theorem fixedResidueVandermonde_det_eq_zero_mod_aux
    {q : ℕ} (hq : q.Prime) (c : ℤ) :
    (Matrix.vandermonde (fun v : Fin q =>
      ((fixedResidueRow q c v : ℤ) : ZMod q))).det = 0 := by
  have hq2 : 2 ≤ q := hq.two_le
  let i0 : Fin q := ⟨0, by omega⟩
  let i1 : Fin q := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  apply Matrix.det_zero_of_row_eq hne
  funext j
  have h0 : ((fixedResidueRow q c i0 : ℤ) : ZMod q) = (c : ZMod q) := by
    unfold fixedResidueRow
    push_cast
    simp
  have h1 : ((fixedResidueRow q c i1 : ℤ) : ZMod q) = (c : ZMod q) := by
    unfold fixedResidueRow
    push_cast
    simp
  simp [Matrix.vandermonde, h0, h1]

/-- Combined rank-jump certificate after fixing an auxiliary residue: full
rank over `ℚ`, collapsed rank modulo `q`. -/
theorem fixedResidue_rankJump
    {q : ℕ} (hq : q.Prime) (c : ℤ) :
    (Matrix.vandermonde (fun v : Fin q =>
      ((fixedResidueRow q c v : ℤ) : ℚ))).det ≠ 0 ∧
    (Matrix.vandermonde (fun v : Fin q =>
      ((fixedResidueRow q c v : ℤ) : ZMod q))).det = 0 :=
  ⟨fixedResidueVandermonde_det_ne_zero hq c,
    fixedResidueVandermonde_det_eq_zero_mod_aux hq c⟩

/-- The four-part Bombieri certificate needed by M270.3 for a target `N`:
1. an auxiliary integral tensor already a Frobenius `r`-th power at an
   auxiliary prime `q`;
2. an independent degree/size measure, not the Archimedean log-size of the
   same integral entry;
3. a positive rank increase after fixing auxiliary residues;
4. a signed pairing functional on the auxiliary integer tensor. -/
structure BombieriTypeIICertificate (N : ℕ) where
  auxPrime : ℕ
  auxPrime_prime : auxPrime.Prime
  exponent : ℕ
  exponent_pos : 0 < exponent
  exponent_frobenius : ∃ k : ℕ, 1 ≤ k ∧ exponent = auxPrime ^ k
  baseTensor : Fin (N + 1) × Fin (N + 1) → ℤ
  auxTensor : Fin (N + 1) × Fin (N + 1) → ℤ
  auxTensor_power : ∀ x, auxTensor x = (baseTensor x) ^ exponent
  independentDegree : ℝ
  independentDegree_nonneg : 0 ≤ independentDegree
  rankModAux : ℕ
  rankIntegral : ℕ
  rank_increase : rankModAux < rankIntegral
  signedPairing : (Fin (N + 1) × Fin (N + 1) → ℤ) → ℝ

/-- Signed pairing value of the auxiliary tensor itself. -/
noncomputable def BombieriTypeIICertificate.signedValue {N : ℕ}
    (C : BombieriTypeIICertificate N) : ℝ :=
  C.signedPairing C.auxTensor

/-- The Bombieri local multiplicity consequence: a prime dividing a base
entry divides the auxiliary tensor entry with exponent `C.exponent`. -/
theorem bombieriCertificate_localMultiplicity
    {N : ℕ} (C : BombieriTypeIICertificate N) {p : ℕ}
    {x : Fin (N + 1) × Fin (N + 1)}
    (hdvd : (p : ℤ) ∣ C.baseTensor x) :
    ((p : ℤ) ^ C.exponent) ∣ C.auxTensor x := by
  rw [C.auxTensor_power x]
  exact pow_dvd_pow_of_dvd hdvd C.exponent

/-- Frobenius at the auxiliary prime preserves the entry modulo `q` when the
exponent is a positive power of `q`. -/
theorem bombieriCertificate_residueCongruence
    {N : ℕ} (C : BombieriTypeIICertificate N)
    (x : Fin (N + 1) × Fin (N + 1)) :
    ((C.baseTensor x ^ C.exponent : ℤ) : ZMod C.auxPrime) =
      (C.baseTensor x : ZMod C.auxPrime) := by
  rcases C.exponent_frobenius with ⟨k, hk, hpow⟩
  have h := zmod_pow_prime_pow_eq_self C.auxPrime_prime
    (C.baseTensor x : ZMod C.auxPrime) hk
  rw [hpow]
  simpa [Int.cast_pow] using h

/-- The exact signed-degree gain theorem required for a Bombieri certificate.
Unlike M270's same-entry product-formula obstruction, the conclusion is an
independent degree bound, not `intEntryArchHeight` of the same integer. -/
def BombieriTypeIIGain (N : ℕ) (C : BombieriTypeIICertificate N) : Prop :=
  ∀ (ε : ℝ), 0 < ε → Even N →
    ε * (N : ℝ) ≤ |C.signedValue| →
      ε * (N : ℝ) ≤ C.independentDegree

/-- At a fixed positive even target, the gain is exactly a size comparison. -/
theorem bombieriTypeIIGain_iff_abs_signedValue_le_independentDegree
    {N : ℕ} (hN : 0 < N) (hEven : Even N) (C : BombieriTypeIICertificate N) :
    BombieriTypeIIGain N C ↔ |C.signedValue| ≤ C.independentDegree := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  constructor
  · intro hGain
    by_cases hzero : |C.signedValue| = 0
    · rw [hzero]
      exact C.independentDegree_nonneg
    · have hVpos : 0 < |C.signedValue| :=
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzero)
      let e := |C.signedValue| / (N : ℝ)
      have he : 0 < e := div_pos hVpos hNR
      have heN : e * (N : ℝ) = |C.signedValue| := by
        dsimp [e]
        field_simp
      have hg := hGain e he hEven heN.le
      rwa [heN] at hg
  · intro hbound e he _hEven htail
    exact htail.trans hbound

/-- A global Bombieri-style Type-II interface: at every target `N` it has a
Frobenius auxiliary-power certificate, its gain theorem, a signed pairing
bridge to `rawTypeII N`, and an independent `o(N)` degree budget. -/
structure BombieriTypeIIInterface where
  certificate : ∀ N : ℕ, BombieriTypeIICertificate N
  gain : ∀ N : ℕ, BombieriTypeIIGain N (certificate N)
  signed_pairing_bridge : ∀ N : ℕ, Even N →
    (certificate N).signedValue = rawTypeII N
  degree_budget : ∀ (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    (certificate N).independentDegree ≤ ε * (N : ℝ)

/-- A Bombieri-style interface with independent degree budget and signed
pairing bridge implies the raw Type-II estimate `T_II(N) = o(N)`. -/
theorem rawTypeII_littleO_of_bombieriInterface
    (I : BombieriTypeIIInterface) : RawTypeIILittleO := by
  intro ε hε
  obtain ⟨N₀, hbudget⟩ := I.degree_budget (ε / 2) (by positivity)
  refine ⟨max N₀ 1, ?_⟩
  intro N hN hEven
  have hNge1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_contra hnot
  have hlarge : ε * (N : ℝ) ≤ |rawTypeII N| := le_of_lt (lt_of_not_ge hnot)
  have hbridge := I.signed_pairing_bridge N hEven
  have hlargeCert : ε * (N : ℝ) ≤ |(I.certificate N).signedValue| := by
    rw [hbridge]
    exact hlarge
  have hgain := I.gain N ε hε hEven hlargeCert
  have hsmall : (I.certificate N).independentDegree ≤ (ε / 2) * (N : ℝ) :=
    hbudget N (le_trans (le_max_left N₀ 1) hN) hEven
  have hhalf : (ε / 2) * (N : ℝ) < ε * (N : ℝ) := by nlinarith
  linarith


/-! ## M273: concrete Goldbach Frobenius base and auxiliary tensors -/

/-- Prime-power version of the Frobenius divisibility: if
`N - m*n = p^a` with `a ≥ 1`, then every evaluation of
`z^(m*n+1) - z^N` is divisible by `p`.  This covers the prime-power
support of `vonMangoldt` in the raw Type-II sum. -/
theorem intIncidenceTensor_dvd_of_primePower
    {N p a m n : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (heq : p ^ a = N - m * n) (hmn : m * n ≤ N) (z : ℤ) :
    (p : ℤ) ∣ intIncidenceTensor N p m n z := by
  have : Fact p.Prime := ⟨hp⟩
  have hN : N = m * n + p ^ a := by omega
  have hcast : (intIncidenceTensor N p m n z : ZMod p) = 0 := by
    simp only [intIncidenceTensor, Int.cast_sub, Int.cast_pow]
    rw [hN]
    have hzpow : (z : ZMod p) ^ (p ^ a) = (z : ZMod p) :=
      zmod_pow_prime_pow_eq_self hp (z : ZMod p) ha
    calc
      (z : ZMod p) ^ (m * n + 1) - (z : ZMod p) ^ (m * n + p ^ a)
          = (z : ZMod p) ^ (m * n) * (z : ZMod p) -
              (z : ZMod p) ^ (m * n) * (z : ZMod p) ^ (p ^ a) := by
            rw [pow_succ, pow_add]
      _ = 0 := by
            rw [hzpow]
            ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (intIncidenceTensor N p m n z) p).mp hcast

/-- Goldbach Frobenius base tensor at a grid point `(m,n)`, using the
integer evaluation at `z = 2`:
`2^(m*n+1) - 2^N`. -/
def goldbachBaseTensorAt (N m n : ℕ) : ℤ :=
  intIncidenceTensor N (N - m * n) m n 2

/-- The base tensor on the `(N+1) × (N+1)` Type-II grid. -/
def goldbachBaseTensor (N : ℕ) :
    Fin (N + 1) × Fin (N + 1) → ℤ :=
  fun x => goldbachBaseTensorAt N x.1.val x.2.val

/-- Frobenius `q^k`-power auxiliary tensor associated with the Goldbach
Frobenius base tensor.  Since the exponent is a power of the auxiliary
prime `q`, the auxiliary tensor is already an exact `q^k`-th power
entrywise. -/
def goldbachAuxTensor (N q k : ℕ) :
    Fin (N + 1) × Fin (N + 1) → ℤ :=
  pointwisePowerTensor (goldbachBaseTensor N) (q ^ k)

@[simp] theorem goldbachAuxTensor_apply (N q k : ℕ)
    (x : Fin (N + 1) × Fin (N + 1)) :
    goldbachAuxTensor N q k x = (goldbachBaseTensor N x) ^ (q ^ k) := rfl

/-- The base tensor evaluation is divisible by any prime `p` with
`p = N - m*n`. -/
theorem goldbachBaseTensorAt_dvd_of_incidence
    {N p m n : ℕ} (hp : p.Prime) (heq : p = N - m * n)
    (hmn : m * n ≤ N) :
    (p : ℤ) ∣ goldbachBaseTensorAt N m n := by
  unfold goldbachBaseTensorAt
  exact intIncidenceTensor_dvd_of_incidence hp heq hmn 2

/-- The base tensor evaluation is also divisible by the prime `p` in the
prime-power case `p^a = N - m*n`, which is exactly the support relevant
to `vonMangoldt`. -/
theorem goldbachBaseTensorAt_dvd_of_primePower
    {N p a m n : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (heq : p ^ a = N - m * n) (hmn : m * n ≤ N) :
    (p : ℤ) ∣ goldbachBaseTensorAt N m n := by
  unfold goldbachBaseTensorAt
  exact intIncidenceTensor_dvd_of_primePower hp ha heq hmn 2

/-- Grid form of `goldbachBaseTensorAt_dvd_of_incidence`. -/
theorem goldbachBaseTensor_dvd_of_incidence
    {N p m n : ℕ} (hp : p.Prime) (heq : p = N - m * n)
    (hmn : m * n ≤ N) (hm : m ≤ N) (hn : n ≤ N) :
    (p : ℤ) ∣ goldbachBaseTensor N
      (⟨m, Nat.lt_succ_of_le hm⟩, ⟨n, Nat.lt_succ_of_le hn⟩) := by
  simpa [goldbachBaseTensor] using
    (goldbachBaseTensorAt_dvd_of_incidence (N := N) (p := p) (m := m) (n := n)
      hp heq hmn)

/-- Grid form of `goldbachBaseTensorAt_dvd_of_primePower`. -/
theorem goldbachBaseTensor_dvd_of_primePower
    {N p a m n : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (heq : p ^ a = N - m * n) (hmn : m * n ≤ N)
    (hm : m ≤ N) (hn : n ≤ N) :
    (p : ℤ) ∣ goldbachBaseTensor N
      (⟨m, Nat.lt_succ_of_le hm⟩, ⟨n, Nat.lt_succ_of_le hn⟩) := by
  simpa [goldbachBaseTensor] using
    (goldbachBaseTensorAt_dvd_of_primePower (N := N) (p := p) (a := a)
      (m := m) (n := n) hp ha heq hmn)

/-- The auxiliary tensor is literally a `q^k`-th power of the base tensor. -/
theorem goldbachAuxTensor_isPointwiseRthPower (N q k : ℕ) :
    IsPointwiseRthPower (goldbachAuxTensor N q k) (q ^ k) :=
  ⟨goldbachBaseTensor N, rfl⟩

/-- Local multiplicity `p^(q^k)` on the auxiliary tensor at a prime
incidence `p = N - m*n`. -/
theorem goldbachAuxTensor_dvd_pow_of_incidence
    {N p m n q k : ℕ} (hp : p.Prime) (heq : p = N - m * n)
    (hmn : m * n ≤ N) (hm : m ≤ N) (hn : n ≤ N) :
    ((p : ℤ) ^ (q ^ k)) ∣
      goldbachAuxTensor N q k
        (⟨m, Nat.lt_succ_of_le hm⟩, ⟨n, Nat.lt_succ_of_le hn⟩) := by
  unfold goldbachAuxTensor pointwisePowerTensor
  exact pow_dvd_pow_of_dvd
    (goldbachBaseTensor_dvd_of_incidence (N := N) (p := p) (m := m) (n := n)
      hp heq hmn hm hn) (q ^ k)

/-- Local multiplicity `p^(q^k)` on the auxiliary tensor in the
prime-power case `p^a = N - m*n`. -/
theorem goldbachAuxTensor_dvd_pow_of_primePower
    {N p a m n q k : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (heq : p ^ a = N - m * n) (hmn : m * n ≤ N)
    (hm : m ≤ N) (hn : n ≤ N) :
    ((p : ℤ) ^ (q ^ k)) ∣
      goldbachAuxTensor N q k
        (⟨m, Nat.lt_succ_of_le hm⟩, ⟨n, Nat.lt_succ_of_le hn⟩) := by
  unfold goldbachAuxTensor pointwisePowerTensor
  exact pow_dvd_pow_of_dvd
    (goldbachBaseTensor_dvd_of_primePower (N := N) (p := p) (a := a)
      (m := m) (n := n) hp ha heq hmn hm hn) (q ^ k)

/-- Modulo the auxiliary prime `q`, the Frobenius auxiliary tensor preserves
the base residue whenever the exponent is `q^k` with `k ≥ 1`. -/
theorem goldbachAuxTensor_residueCongruence
    {N q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k)
    (x : Fin (N + 1) × Fin (N + 1)) :
    ((goldbachAuxTensor N q k x : ℤ) : ZMod q) =
      (goldbachBaseTensor N x : ZMod q) := by
  unfold goldbachAuxTensor pointwisePowerTensor
  have h := zmod_pow_prime_pow_eq_self hq (goldbachBaseTensor N x : ZMod q) hk
  simpa [Int.cast_pow] using h


/-- Explicit check of the construction at the M271 target `N = 24`:
the nonzero term `(m,n) = (2,4)` has `N - m*n = 16 = 2^4`, so the
prime-power Frobenius certificate gives local `2`-divisibility. -/
theorem goldbachBaseTensorAt_twentyFour_two_four :
    (2 : ℤ) ∣ goldbachBaseTensorAt 24 2 4 := by
  have h := goldbachBaseTensorAt_dvd_of_primePower
    (N := 24) (p := 2) (a := 4) (m := 2) (n := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- Corresponding local multiplicity on the auxiliary tensor at `N = 24`. -/
theorem goldbachAuxTensor_twentyFour_two_four_dvd_pow (q k : ℕ) :
    ((2 : ℤ) ^ (q ^ k)) ∣
      goldbachAuxTensor 24 q k
        ((⟨2, by norm_num⟩, ⟨4, by norm_num⟩) :
          Fin (24 + 1) × Fin (24 + 1)) := by
  apply goldbachAuxTensor_dvd_pow_of_primePower
    (N := 24) (p := 2) (a := 4) (m := 2) (n := 4) (q := q) (k := k)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- Plug the concrete Goldbach Frobenius base/aux tensors into the M272
certificate schema, leaving the independent degree, rank slots, and signed
pairing as explicit parameters to be constructed later. -/
def goldbachFrobeniusCertificate
    (N q k : ℕ) (hq : q.Prime) (hk : 1 ≤ k)
    (independentDegree : ℝ) (hdegree : 0 ≤ independentDegree)
    (rankModAux rankIntegral : ℕ) (hrank : rankModAux < rankIntegral)
    (signedPairing : (Fin (N + 1) × Fin (N + 1) → ℤ) → ℝ) :
    BombieriTypeIICertificate N where
  auxPrime := q
  auxPrime_prime := hq
  exponent := q ^ k
  exponent_pos := pow_pos hq.pos k
  exponent_frobenius := ⟨k, hk, rfl⟩
  baseTensor := goldbachBaseTensor N
  auxTensor := goldbachAuxTensor N q k
  auxTensor_power := goldbachAuxTensor_apply N q k
  independentDegree := independentDegree
  independentDegree_nonneg := hdegree
  rankModAux := rankModAux
  rankIntegral := rankIntegral
  rank_increase := hrank
  signedPairing := signedPairing


/-! ## M274: Goldbach-specific support degree and its `o(N)` bound -/

/-- The `N^(1/5)` Type-II cutoff as a named function. -/
noncomputable def goldbachCutoff (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊

/-- The support condition of the Type-II block with cutoff `N^(1/5)`. -/
def goldbachTypeIISupport (N m n : ℕ) : Prop :=
  goldbachCutoff N < m ∧ goldbachCutoff N < n ∧ 2 * (m * n) < N

/-- The independent support-degree bound `N / (U_N + 1)`, where
`U_N = floor(N^(1/5))`.  This bounds the largest `m` or `n` coordinate
that can occur in the Type-II support, and is asymptotic to
`N^(4/5) = o(N)`. -/
noncomputable def goldbachSupportDegree (N : ℕ) : ℝ :=
  (N : ℝ) / ((goldbachCutoff N : ℝ) + 1)

theorem goldbachSupportDegree_nonneg (N : ℕ) :
    0 ≤ goldbachSupportDegree N := by
  unfold goldbachSupportDegree
  positivity

/-- The cutoff tends to infinity: for every `M`, eventually
`floor(N^(1/5)) ≥ M`. -/
lemma exists_goldbachCutoff_ge (M : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ goldbachCutoff N := by
  refine ⟨M ^ 5, ?_⟩
  intro N hN
  unfold goldbachCutoff
  apply Nat.le_floor
  have hMN : (M : ℝ) ^ 5 ≤ (N : ℝ) := by
    have hNat : M ^ 5 ≤ N := hN
    have hcast : ((M ^ 5 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNat
    simpa using hcast
  have hpow : ((M : ℝ) ^ 5) ^ (1 / 5 : ℝ) = (M : ℝ) := by
    rw [← Real.rpow_natCast (M : ℝ) 5]
    rw [← Real.rpow_mul (Nat.cast_nonneg M)]
    norm_num
  calc
    (M : ℝ) = ((M : ℝ) ^ 5) ^ (1 / 5 : ℝ) := hpow.symm
    _ ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hMN (by norm_num)

/-- Every `m` (and symmetrically every `n`) occurring in the Type-II support
is bounded by the independent support degree. -/
theorem goldbachTypeIISupport_coord_le {N m n : ℕ}
    (h : goldbachTypeIISupport N m n) :
    (m : ℝ) ≤ goldbachSupportDegree N ∧
      (n : ℝ) ≤ goldbachSupportDegree N := by
  obtain ⟨hUm, hUn, h2mn⟩ := h
  have hmul_lt_N : m * n < N := by omega
  have hm_bound_nat : m * (goldbachCutoff N + 1) < N := by
    have hn_ge : goldbachCutoff N + 1 ≤ n := Nat.succ_le_of_lt hUn
    have hmul_le : m * (goldbachCutoff N + 1) ≤ m * n :=
      Nat.mul_le_mul_left m hn_ge
    omega
  have hn_bound_nat : (goldbachCutoff N + 1) * n < N := by
    have hm_ge : goldbachCutoff N + 1 ≤ m := Nat.succ_le_of_lt hUm
    have hmul_le : (goldbachCutoff N + 1) * n ≤ m * n :=
      Nat.mul_le_mul_right n hm_ge
    omega
  have hden_pos : (0 : ℝ) < (goldbachCutoff N : ℝ) + 1 := by positivity
  have hm_cast : (m : ℝ) * ((goldbachCutoff N : ℝ) + 1) < (N : ℝ) := by
    have hcast : ((m * (goldbachCutoff N + 1) : ℕ) : ℝ) < (N : ℝ) := by
      exact_mod_cast hm_bound_nat
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast
  have hn_cast : (n : ℝ) * ((goldbachCutoff N : ℝ) + 1) < (N : ℝ) := by
    have hcast : (((goldbachCutoff N + 1) * n : ℕ) : ℝ) < (N : ℝ) := by
      exact_mod_cast hn_bound_nat
    have hcast' : ((goldbachCutoff N : ℝ) + 1) * (n : ℝ) < (N : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast
    linarith
  constructor
  · unfold goldbachSupportDegree
    exact le_of_lt ((lt_div_iff₀ hden_pos).mpr hm_cast)
  · unfold goldbachSupportDegree
    exact le_of_lt ((lt_div_iff₀ hden_pos).mpr hn_cast)

/-- The Goldbach Type-II independent support degree is `o(N)`. -/
theorem goldbachSupportDegree_littleO :
    ∀ e : ℝ, 0 < e → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      goldbachSupportDegree N ≤ e * (N : ℝ) := by
  intro e he
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / e)
  obtain ⟨N₀, hN₀⟩ := exists_goldbachCutoff_ge (M + 1)
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hNcut : M + 1 ≤ goldbachCutoff N :=
    hN₀ N (le_trans (le_max_left N₀ 1) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hden_pos : (0 : ℝ) < (goldbachCutoff N : ℝ) + 1 := by positivity
  have hden_ge : (1 / e : ℝ) ≤ (goldbachCutoff N : ℝ) + 1 := by
    have hM1 : (1 / e : ℝ) < (M : ℝ) := hM
    have hMcast : (M : ℝ) + 1 ≤ (goldbachCutoff N : ℝ) := by
      have : ((M + 1 : ℕ) : ℝ) ≤ (goldbachCutoff N : ℝ) := by exact_mod_cast hNcut
      simpa [Nat.cast_add, Nat.cast_one] using this
    linarith
  have hmul_ge : (1 : ℝ) ≤ e * ((goldbachCutoff N : ℝ) + 1) := by
    have h := (div_le_iff₀ he).mp hden_ge
    -- h : 1 ≤ (den) * e
    nlinarith
  have hNle : (N : ℝ) ≤ (e * (N : ℝ)) * ((goldbachCutoff N : ℝ) + 1) := by
    have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    calc
      (N : ℝ) = 1 * (N : ℝ) := by ring
      _ ≤ (e * ((goldbachCutoff N : ℝ) + 1)) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hmul_ge hNnonneg
      _ = (e * (N : ℝ)) * ((goldbachCutoff N : ℝ) + 1) := by ring
  unfold goldbachSupportDegree
  exact (div_le_iff₀ hden_pos).mpr hNle

/-- Filtered Goldbach Frobenius base tensor supported on the Type-II block. -/
noncomputable def goldbachTypeIIBaseTensorAt (N m n : ℕ) : ℤ :=
  by classical exact if goldbachTypeIISupport N m n then goldbachBaseTensorAt N m n else 0

noncomputable def goldbachTypeIIBaseTensor (N : ℕ) :
    Fin (N + 1) × Fin (N + 1) → ℤ :=
  fun x => goldbachTypeIIBaseTensorAt N x.1.val x.2.val

noncomputable def goldbachTypeIIAuxTensor (N q k : ℕ) :
    Fin (N + 1) × Fin (N + 1) → ℤ :=
  pointwisePowerTensor (goldbachTypeIIBaseTensor N) (q ^ k)

@[simp] theorem goldbachTypeIIAuxTensor_apply (N q k : ℕ)
    (x : Fin (N + 1) × Fin (N + 1)) :
    goldbachTypeIIAuxTensor N q k x =
      (goldbachTypeIIBaseTensor N x) ^ (q ^ k) := rfl

theorem goldbachTypeIIBaseTensorAt_eq_zero_of_not_support
    {N m n : ℕ} (h : ¬ goldbachTypeIISupport N m n) :
    goldbachTypeIIBaseTensorAt N m n = 0 := by
  unfold goldbachTypeIIBaseTensorAt
  rw [ite_eq_right h]

/-- Nonzero entries of the Type-II-filtered base tensor have coordinates
bounded by `goldbachSupportDegree N`. -/
theorem goldbachTypeIIBaseTensor_support_coord_le {N : ℕ}
    (x : Fin (N + 1) × Fin (N + 1))
    (hx : goldbachTypeIIBaseTensor N x ≠ 0) :
    (x.1.val : ℝ) ≤ goldbachSupportDegree N ∧
      (x.2.val : ℝ) ≤ goldbachSupportDegree N := by
  have hsupp : goldbachTypeIISupport N x.1.val x.2.val := by
    by_contra h
    have hzero : goldbachTypeIIBaseTensorAt N x.1.val x.2.val = 0 :=
      goldbachTypeIIBaseTensorAt_eq_zero_of_not_support h
    exact hx (by simpa [goldbachTypeIIBaseTensor] using hzero)
  exact goldbachTypeIISupport_coord_le hsupp

theorem goldbachTypeIIBaseTensorAt_dvd_of_incidence
    {N p m n : ℕ} (hp : p.Prime) (heq : p = N - m * n)
    (hmn : m * n ≤ N) (hsupp : goldbachTypeIISupport N m n) :
    (p : ℤ) ∣ goldbachTypeIIBaseTensorAt N m n := by
  unfold goldbachTypeIIBaseTensorAt
  rw [ite_eq_left hsupp]
  exact goldbachBaseTensorAt_dvd_of_incidence hp heq hmn

theorem goldbachTypeIIBaseTensorAt_dvd_of_primePower
    {N p a m n : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (heq : p ^ a = N - m * n) (hmn : m * n ≤ N)
    (hsupp : goldbachTypeIISupport N m n) :
    (p : ℤ) ∣ goldbachTypeIIBaseTensorAt N m n := by
  unfold goldbachTypeIIBaseTensorAt
  rw [ite_eq_left hsupp]
  exact goldbachBaseTensorAt_dvd_of_primePower hp ha heq hmn

theorem goldbachTypeIIBaseTensor_dvd_of_primePower
    {N p a m n : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (heq : p ^ a = N - m * n) (hmn : m * n ≤ N)
    (hsupp : goldbachTypeIISupport N m n)
    (hm : m ≤ N) (hn : n ≤ N) :
    (p : ℤ) ∣ goldbachTypeIIBaseTensor N
      (⟨m, Nat.lt_succ_of_le hm⟩, ⟨n, Nat.lt_succ_of_le hn⟩) := by
  simpa [goldbachTypeIIBaseTensor] using
    (goldbachTypeIIBaseTensorAt_dvd_of_primePower (N := N) (p := p) (a := a)
      (m := m) (n := n) hp ha heq hmn hsupp)

theorem goldbachTypeIIAuxTensor_isPointwiseRthPower (N q k : ℕ) :
    IsPointwiseRthPower (goldbachTypeIIAuxTensor N q k) (q ^ k) :=
  ⟨goldbachTypeIIBaseTensor N, rfl⟩

theorem goldbachTypeIIAuxTensor_dvd_pow_of_primePower
    {N p a m n q k : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (heq : p ^ a = N - m * n) (hmn : m * n ≤ N)
    (hsupp : goldbachTypeIISupport N m n)
    (hm : m ≤ N) (hn : n ≤ N) :
    ((p : ℤ) ^ (q ^ k)) ∣
      goldbachTypeIIAuxTensor N q k
        (⟨m, Nat.lt_succ_of_le hm⟩, ⟨n, Nat.lt_succ_of_le hn⟩) := by
  unfold goldbachTypeIIAuxTensor pointwisePowerTensor
  exact pow_dvd_pow_of_dvd
    (goldbachTypeIIBaseTensor_dvd_of_primePower (N := N) (p := p) (a := a)
      (m := m) (n := n) hp ha heq hmn hsupp hm hn) (q ^ k)

theorem goldbachTypeIIAuxTensor_residueCongruence
    {N q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k)
    (x : Fin (N + 1) × Fin (N + 1)) :
    ((goldbachTypeIIAuxTensor N q k x : ℤ) : ZMod q) =
      (goldbachTypeIIBaseTensor N x : ZMod q) := by
  unfold goldbachTypeIIAuxTensor pointwisePowerTensor
  have h := zmod_pow_prime_pow_eq_self hq (goldbachTypeIIBaseTensor N x : ZMod q) hk
  simpa [Int.cast_pow] using h

/-- Certificate constructor using the concrete Type-II support degree
`N / (U_N + 1)` as the independent degree.  Rank slots and signed pairing
remain parameters. -/
noncomputable def goldbachTypeIIFrobeniusCertificate
    (N q k : ℕ) (hq : q.Prime) (hk : 1 ≤ k)
    (rankModAux rankIntegral : ℕ) (hrank : rankModAux < rankIntegral)
    (signedPairing : (Fin (N + 1) × Fin (N + 1) → ℤ) → ℝ) :
    BombieriTypeIICertificate N where
  auxPrime := q
  auxPrime_prime := hq
  exponent := q ^ k
  exponent_pos := pow_pos hq.pos k
  exponent_frobenius := ⟨k, hk, rfl⟩
  baseTensor := goldbachTypeIIBaseTensor N
  auxTensor := goldbachTypeIIAuxTensor N q k
  auxTensor_power := goldbachTypeIIAuxTensor_apply N q k
  independentDegree := goldbachSupportDegree N
  independentDegree_nonneg := goldbachSupportDegree_nonneg N
  rankModAux := rankModAux
  rankIntegral := rankIntegral
  rank_increase := hrank
  signedPairing := signedPairing


/-! ## M275: rank retention after fixing Goldbach auxiliary residues -/

/-- Lift of an auxiliary residue `c` modulo `q` by the digit `v ∈ Fin q`:
`q*v + c`. -/
def goldbachResidueLift (q c v : ℕ) : ℤ :=
  (q : ℤ) * (v : ℤ) + (c : ℤ)

/-- Goldbach Frobenius row value at the lifted auxiliary residue:
`(q*v + c)^e`, where `e = m*n + 1` in the Type-II encoding. -/
def goldbachResiduePowerValue (q c e v : ℕ) : ℤ :=
  (goldbachResidueLift q c v) ^ e

/-- Vandermonde matrix of the Goldbach residue-lift rows over `ℚ`. -/
def goldbachResiduePowerMatrix (q c e : ℕ) :
    Matrix (Fin q) (Fin q) ℚ :=
  Matrix.vandermonde (fun v : Fin q =>
    ((goldbachResiduePowerValue q c e v.val : ℤ) : ℚ))

/-- Reduction of the same matrix modulo the auxiliary prime `q`. -/
def goldbachResiduePowerMatrixMod (q c e : ℕ) :
    Matrix (Fin q) (Fin q) (ZMod q) :=
  Matrix.vandermonde (fun v : Fin q =>
    ((goldbachResiduePowerValue q c e v.val : ℤ) : ZMod q))

/-- Fixing the auxiliary residue `c` mod `q` retains full rank over `ℚ`:
the `q` lifted row values are distinct and the Vandermonde determinant is
nonzero. -/
theorem goldbachResiduePowerMatrix_det_ne_zero
    {q c e : ℕ} (hq : q.Prime) (he : 0 < e) :
    (goldbachResiduePowerMatrix q c e).det ≠ 0 := by
  unfold goldbachResiduePowerMatrix
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j hij
  by_contra hne
  have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
  let y : Fin q → ℚ := fun v => (q : ℚ) * (v.val : ℚ) + (c : ℚ)
  have hy_eq : y i ^ e = y j ^ e := by
    have hcast : ((goldbachResiduePowerValue q c e i.val : ℤ) : ℚ) =
        ((goldbachResiduePowerValue q c e j.val : ℤ) : ℚ) := hij
    simpa [y, goldbachResiduePowerValue, goldbachResidueLift, Int.cast_pow] using hcast
  have hy_nonneg : ∀ v : Fin q, 0 ≤ y v := by
    intro v
    dsimp [y]
    positivity
  have hpow_ne : y i ^ e ≠ y j ^ e := by
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
    · have hy_lt : y i < y j := by
        dsimp [y]
        have hval : (i.val : ℚ) < (j.val : ℚ) := by exact_mod_cast hlt
        nlinarith
      have hltpow :=
        (pow_lt_pow_iff_left₀ (hy_nonneg i) (hy_nonneg j) (Nat.ne_of_gt he)).mpr hy_lt
      exact ne_of_lt hltpow
    · have hy_lt : y j < y i := by
        dsimp [y]
        have hval : (j.val : ℚ) < (i.val : ℚ) := by exact_mod_cast hgt
        nlinarith
      have hltpow :=
        (pow_lt_pow_iff_left₀ (hy_nonneg j) (hy_nonneg i) (Nat.ne_of_gt he)).mpr hy_lt
      exact ne_of_gt hltpow
  exact hpow_ne hy_eq

/-- Modulo the auxiliary prime `q`, all fixed-residue lifts reduce to the
same residue `c`, so the reduced Vandermonde determinant vanishes. -/
theorem goldbachResiduePowerMatrixMod_det_eq_zero
    {q c e : ℕ} (hq : q.Prime) :
    (goldbachResiduePowerMatrixMod q c e).det = 0 := by
  unfold goldbachResiduePowerMatrixMod
  have hq2 : 2 ≤ q := hq.two_le
  let i0 : Fin q := ⟨0, by omega⟩
  let i1 : Fin q := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  apply Matrix.det_zero_of_row_eq hne
  funext j
  have hlift0 : ((goldbachResidueLift q c i0.val : ℤ) : ZMod q) = (c : ZMod q) := by
    unfold goldbachResidueLift
    push_cast
    simp
  have hlift1 : ((goldbachResidueLift q c i1.val : ℤ) : ZMod q) = (c : ZMod q) := by
    unfold goldbachResidueLift
    push_cast
    simp
  have hpow0 : ((goldbachResiduePowerValue q c e i0.val : ℤ) : ZMod q) =
      (c : ZMod q) ^ e := by
    unfold goldbachResiduePowerValue
    push_cast
    rw [hlift0]
  have hpow1 : ((goldbachResiduePowerValue q c e i1.val : ℤ) : ZMod q) =
      (c : ZMod q) ^ e := by
    unfold goldbachResiduePowerValue
    push_cast
    rw [hlift1]
  simp [Matrix.vandermonde, hpow0, hpow1]

/-- Combined Goldbach rank-retention statement: after fixing the auxiliary
residue `c` modulo `q`, the lifted rows retain full rank over `ℚ` while
their reduction modulo `q` collapses. -/
theorem goldbachFixedResidue_rankRetention
    {q c e : ℕ} (hq : q.Prime) (he : 0 < e) :
    (goldbachResiduePowerMatrix q c e).det ≠ 0 ∧
      (goldbachResiduePowerMatrixMod q c e).det = 0 :=
  ⟨goldbachResiduePowerMatrix_det_ne_zero hq he,
    goldbachResiduePowerMatrixMod_det_eq_zero hq⟩

/-- Type-II specialization with Goldbach Frobenius exponent `e = m*n + 1`. -/
theorem goldbachTypeIIResidue_rankRetention
    {q c m n : ℕ} (hq : q.Prime) :
    (goldbachResiduePowerMatrix q c (m * n + 1)).det ≠ 0 ∧
      (goldbachResiduePowerMatrixMod q c (m * n + 1)).det = 0 :=
  goldbachFixedResidue_rankRetention hq (Nat.succ_pos (m * n))

/-- Concrete rank slots extracted from the fixed-residue model: integral rank
`q` versus collapsed residue rank `1`. -/
def goldbachRankModAux : ℕ := 1

def goldbachRankIntegral (q : ℕ) : ℕ := q

theorem goldbachRankSlots_increase {q : ℕ} (hq : q.Prime) :
    goldbachRankModAux < goldbachRankIntegral q :=
  hq.one_lt

/-- Certificate constructor with the support degree and the concrete
Goldbach fixed-residue rank slots filled in. -/
noncomputable def goldbachTypeIIFrobeniusCertificateRanked
    (N q k : ℕ) (hq : q.Prime) (hk : 1 ≤ k)
    (signedPairing : (Fin (N + 1) × Fin (N + 1) → ℤ) → ℝ) :
    BombieriTypeIICertificate N :=
  goldbachTypeIIFrobeniusCertificate N q k hq hk
    goldbachRankModAux (goldbachRankIntegral q) (goldbachRankSlots_increase hq)
    signedPairing


/-! ## M276: the gain/bridge demand is equivalent to the open Type-II estimate -/

/-- The constant pairing functional whose value on every integral tensor is
`rawTypeII N`.  This makes the signed-pairing bridge definitional, but leaves
the gain theorem carrying the entire Type-II estimate. -/
noncomputable def rawTypeIIConstantPairing (N : ℕ)
    (_T : Fin (N + 1) × Fin (N + 1) → ℤ) : ℝ :=
  rawTypeII N

@[simp] theorem rawTypeIIConstantPairing_apply (N : ℕ)
    (T : Fin (N + 1) × Fin (N + 1) → ℤ) :
    rawTypeIIConstantPairing N T = rawTypeII N := rfl

/-- Adjusted independent degree: the support degree enlarged by the actual
signed Type-II size.  Under `RawTypeIILittleO`, this remains `o(N)`; it makes
the gain condition hold definitionally for the constant pairing. -/
noncomputable def goldbachAdjustedDegree (N : ℕ) : ℝ :=
  max (goldbachSupportDegree N) |rawTypeII N|

theorem goldbachAdjustedDegree_nonneg (N : ℕ) :
    0 ≤ goldbachAdjustedDegree N := by
  unfold goldbachAdjustedDegree
  exact le_trans (goldbachSupportDegree_nonneg N) (le_max_left _ _)

theorem goldbachAdjustedDegree_budget
    (h : RawTypeIILittleO) :
    ∀ (e : ℝ), 0 < e → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      goldbachAdjustedDegree N ≤ e * (N : ℝ) := by
  intro e he
  obtain ⟨Ns, hs⟩ := goldbachSupportDegree_littleO (e / 2) (by positivity)
  obtain ⟨Nr, hr⟩ := h (e / 2) (by positivity)
  refine ⟨max Ns Nr, ?_⟩
  intro N hN hEven
  have hsN := hs N (le_trans (le_max_left Ns Nr) hN)
  have hrN := hr N (le_trans (le_max_right Ns Nr) hN) hEven
  have hhalf : (e / 2) * (N : ℝ) ≤ e * (N : ℝ) := by
    have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  unfold goldbachAdjustedDegree
  apply max_le
  · exact hsN.trans hhalf
  · exact hrN.trans hhalf

/-- Certificate constructor with an arbitrary independent degree parameter. -/
noncomputable def goldbachTypeIICertificateWithDegree
    (N q k : ℕ) (hq : q.Prime) (hk : 1 ≤ k)
    (independentDegree : ℝ) (hdegree : 0 ≤ independentDegree)
    (rankModAux rankIntegral : ℕ) (hrank : rankModAux < rankIntegral)
    (signedPairing : (Fin (N + 1) × Fin (N + 1) → ℤ) → ℝ) :
    BombieriTypeIICertificate N where
  auxPrime := q
  auxPrime_prime := hq
  exponent := q ^ k
  exponent_pos := pow_pos hq.pos k
  exponent_frobenius := ⟨k, hk, rfl⟩
  baseTensor := goldbachTypeIIBaseTensor N
  auxTensor := goldbachTypeIIAuxTensor N q k
  auxTensor_power := goldbachTypeIIAuxTensor_apply N q k
  independentDegree := independentDegree
  independentDegree_nonneg := hdegree
  rankModAux := rankModAux
  rankIntegral := rankIntegral
  rank_increase := hrank
  signedPairing := signedPairing

/-- Assuming `RawTypeIILittleO`, the concrete Goldbach certificate with the
constant pairing and adjusted degree supplies a full `BombieriTypeIIInterface`:
the bridge is definitional and the gain is simply `εN ≤ |rawTypeII N| ≤ degree`. -/
noncomputable def bombieriInterface_of_rawTypeII
    (h : RawTypeIILittleO) : BombieriTypeIIInterface where
  certificate N :=
    goldbachTypeIICertificateWithDegree N 2 1
      (by norm_num : Nat.Prime 2) (by norm_num : 1 ≤ 1)
      (goldbachAdjustedDegree N) (goldbachAdjustedDegree_nonneg N)
      goldbachRankModAux (goldbachRankIntegral 2)
      (goldbachRankSlots_increase (by norm_num : Nat.Prime 2))
      (rawTypeIIConstantPairing N)
  gain N := by
    intro e he hEven hlarge
    change e * (N : ℝ) ≤ goldbachAdjustedDegree N
    change e * (N : ℝ) ≤ |rawTypeII N| at hlarge
    exact hlarge.trans (le_max_right (goldbachSupportDegree N) |rawTypeII N|)
  signed_pairing_bridge N _hEven := by
    change rawTypeII N = rawTypeII N
    rfl
  degree_budget := goldbachAdjustedDegree_budget h

/-- Exact equivalence for the current certificate model: a full Bombieri
Type-II interface (gain + bridge + independent `o(N)` degree budget) exists if
and only if the raw Type-II estimate `T_II(N) = o(N)` holds. -/
theorem rawTypeIILittleO_iff_nonempty_bombieriInterface :
    RawTypeIILittleO ↔ Nonempty BombieriTypeIIInterface := by
  constructor
  · intro h
    exact ⟨bombieriInterface_of_rawTypeII h⟩
  · rintro ⟨I⟩
    exact rawTypeII_littleO_of_bombieriInterface I


/-! ## M277: a nonconstant linear pairing extracting rawTypeII from the Frobenius tensor -/

/-- Inside the Type-II support the Frobenius base evaluation at `z = 2` is
nonzero, because `m*n + 1 < N`. -/
lemma goldbachBaseTensorAt_ne_zero_of_support {N m n : ℕ}
    (h : goldbachTypeIISupport N m n) :
    goldbachBaseTensorAt N m n ≠ 0 := by
  obtain ⟨hUm, hUn, h2mn⟩ := h
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := by omega
  have hmn_pos : 0 < m * n := Nat.mul_pos hm_pos hn_pos
  have hmnexp : m * n + 1 < N := by
    have hle : m * n + 1 ≤ 2 * (m * n) := by omega
    omega
  have hpow_ne : (2 : ℤ) ^ (m * n + 1) ≠ (2 : ℤ) ^ N := by
    intro heq
    have hnat : (2 : ℕ) ^ (m * n + 1) ≠ (2 : ℕ) ^ N := by
      exact ne_of_lt (Nat.pow_lt_pow_right (by norm_num : 1 < 2) hmnexp)
    apply hnat
    exact_mod_cast heq
  unfold goldbachBaseTensorAt intIncidenceTensor
  intro heq
  exact hpow_ne (sub_eq_zero.mp heq)

/-- Any nonzero term of the weighted Type-II witness lies in the Type-II
support and therefore has nonzero auxiliary Frobenius tensor value. -/
lemma largeTypeIIWitness_ne_zero_imp_auxTensor_ne_zero
    {N q k : ℕ} (_hq : q.Prime)
    (x : Fin (N + 1) × Fin (N + 1))
    (hx : largeTypeIIWitness N x ≠ 0) :
    goldbachTypeIIAuxTensor N q k x ≠ 0 := by
  have hsupp : goldbachTypeIISupport N x.1.val x.2.val := by
    unfold largeTypeIIWitness largeTypeIIWitnessAt at hx
    unfold goldbachTypeIISupport goldbachCutoff
    by_cases hc : ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ < x.1.val ∧
        ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ < x.2.val ∧
        2 * (x.1.val * x.2.val) < N
    · exact hc
    · rw [ite_eq_right hc] at hx
      exact False.elim (hx rfl)
  have hbase_at : goldbachBaseTensorAt N x.1.val x.2.val ≠ 0 :=
    goldbachBaseTensorAt_ne_zero_of_support hsupp
  have hbase : goldbachTypeIIBaseTensor N x ≠ 0 := by
    unfold goldbachTypeIIBaseTensor goldbachTypeIIBaseTensorAt
    rw [ite_eq_left hsupp]
    exact hbase_at
  rw [goldbachTypeIIAuxTensor_apply]
  exact pow_ne_zero _ hbase

/-- Dual coefficient attached to a grid point: the raw Type-II weight divided
by the nonzero auxiliary Frobenius tensor value at that point. -/
noncomputable def goldbachDualCoeff (N q k : ℕ)
    (x : Fin (N + 1) × Fin (N + 1)) : ℝ :=
  if goldbachTypeIIAuxTensor N q k x = 0 then 0
  else largeTypeIIWitness N x /
    (goldbachTypeIIAuxTensor N q k x : ℝ)

/-- Linear pairing with the dual coefficients. -/
noncomputable def goldbachDualPairing (N q k : ℕ)
    (T : Fin (N + 1) × Fin (N + 1) → ℤ) : ℝ :=
  ∑ x, goldbachDualCoeff N q k x * (T x : ℝ)

@[simp] theorem goldbachDualPairing_zero (N q k : ℕ) :
    goldbachDualPairing N q k (fun _ => 0) = 0 := by
  simp [goldbachDualPairing]

theorem goldbachDualPairing_add (N q k : ℕ)
    (T S : Fin (N + 1) × Fin (N + 1) → ℤ) :
    goldbachDualPairing N q k (fun x => T x + S x) =
      goldbachDualPairing N q k T + goldbachDualPairing N q k S := by
  unfold goldbachDualPairing
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  push_cast
  ring

theorem goldbachDualPairing_intSmul (N q k : ℕ) (c : ℤ)
    (T : Fin (N + 1) × Fin (N + 1) → ℤ) :
    goldbachDualPairing N q k (fun x => c * T x) =
      (c : ℝ) * goldbachDualPairing N q k T := by
  unfold goldbachDualPairing
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  push_cast
  ring

/-- The linear pairing extracts `rawTypeII N` from the concrete Frobenius
auxiliary tensor whenever `q` is prime. -/
theorem goldbachDualPairing_auxTensor
    {N q k : ℕ} (hq : q.Prime) :
    goldbachDualPairing N q k (goldbachTypeIIAuxTensor N q k) = rawTypeII N := by
  unfold goldbachDualPairing
  have hterm : ∀ x : Fin (N + 1) × Fin (N + 1),
      goldbachDualCoeff N q k x * (goldbachTypeIIAuxTensor N q k x : ℝ) =
        largeTypeIIWitness N x := by
    intro x
    by_cases hzero : goldbachTypeIIAuxTensor N q k x = 0
    · unfold goldbachDualCoeff
      rw [ite_eq_left hzero]
      have hw : largeTypeIIWitness N x = 0 := by
        by_contra hne
        exact (largeTypeIIWitness_ne_zero_imp_auxTensor_ne_zero hq x hne) hzero
      rw [hw, zero_mul]
    · unfold goldbachDualCoeff
      rw [ite_eq_right hzero]
      have hcast : (goldbachTypeIIAuxTensor N q k x : ℝ) ≠ 0 := by
        exact_mod_cast hzero
      exact div_mul_cancel₀ _ hcast
  calc
    (∑ x, goldbachDualCoeff N q k x * (goldbachTypeIIAuxTensor N q k x : ℝ))
        = ∑ x, largeTypeIIWitness N x := by
          apply Finset.sum_congr rfl
          intro x _
          exact hterm x
    _ = rawTypeII N := sum_largeTypeIIWitness N

/-- At the M271 target `N = 24`, the pairing is actually nonconstant: its value
on the Frobenius tensor is nonzero while its value on the zero tensor is zero. -/
theorem goldbachDualPairing_twentyFour_nonconstant (q k : ℕ) (hq : q.Prime) :
    goldbachDualPairing 24 q k (goldbachTypeIIAuxTensor 24 q k) ≠
      goldbachDualPairing 24 q k (fun _ => 0) := by
  rw [goldbachDualPairing_auxTensor hq, goldbachDualPairing_zero, rawTypeII_twentyFour]
  have hlog2 : 0 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hsq : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog2
  intro heq
  nlinarith


/-- Full certificate using the nonconstant linear dual pairing as
`signedPairing`. -/
noncomputable def goldbachDualCertificate (N : ℕ) :
    BombieriTypeIICertificate N :=
  goldbachTypeIICertificateWithDegree N 2 1
    (by norm_num : Nat.Prime 2) (by norm_num : 1 ≤ 1)
    (goldbachAdjustedDegree N) (goldbachAdjustedDegree_nonneg N)
    goldbachRankModAux (goldbachRankIntegral 2)
    (goldbachRankSlots_increase (by norm_num : Nat.Prime 2))
    (goldbachDualPairing N 2 1)

theorem goldbachDualCertificate_signedValue (N : ℕ) :
    (goldbachDualCertificate N).signedValue = rawTypeII N :=
  goldbachDualPairing_auxTensor (by norm_num : Nat.Prime 2)

/-- Assuming `RawTypeIILittleO`, the nonconstant linear dual pairing supplies
a full `BombieriTypeIIInterface` with the exact bridge to `rawTypeII`. -/
noncomputable def bombieriInterface_of_rawTypeII_dual
    (h : RawTypeIILittleO) : BombieriTypeIIInterface where
  certificate := goldbachDualCertificate
  gain N := by
    intro e he hEven hlarge
    have hpair := goldbachDualCertificate_signedValue N
    rw [hpair] at hlarge
    change e * (N : ℝ) ≤ goldbachAdjustedDegree N
    exact hlarge.trans (le_max_right (goldbachSupportDegree N) |rawTypeII N|)
  signed_pairing_bridge N _hEven := goldbachDualCertificate_signedValue N
  degree_budget := goldbachAdjustedDegree_budget h

/-- Equivalence with the nonconstant linear bridge: a full interface exists iff
`RawTypeIILittleO` holds. -/
theorem rawTypeIILittleO_iff_nonempty_bombieriInterface_dual :
    RawTypeIILittleO ↔ Nonempty BombieriTypeIIInterface := by
  constructor
  · intro h
    exact ⟨bombieriInterface_of_rawTypeII_dual h⟩
  · rintro ⟨I⟩
    exact rawTypeII_littleO_of_bombieriInterface I


/-! ## M278: structural independent degree from support and auxiliary residues -/

/-- Structural arithmetic degree of the auxiliary object: the maximum of
the Type-II support-coordinate degree `N/(U_N+1)` and the number `q` of
auxiliary residues.  It does not depend on `rawTypeII N`. -/
noncomputable def goldbachStructuralDegree (N q : ℕ) : ℝ :=
  max (goldbachSupportDegree N) (q : ℝ)

theorem goldbachStructuralDegree_nonneg (N q : ℕ) :
    0 ≤ goldbachStructuralDegree N q := by
  unfold goldbachStructuralDegree
  exact le_trans (goldbachSupportDegree_nonneg N) (le_max_left _ _)

/-- The number of auxiliary residues is bounded by the structural degree. -/
theorem goldbachResidueCount_le_structuralDegree (N q : ℕ) :
    (q : ℝ) ≤ goldbachStructuralDegree N q :=
  le_max_right _ _

/-- Any nonzero entry of the auxiliary Frobenius tensor has both grid
coordinates bounded by the structural degree. -/
theorem goldbachTypeIIAuxTensor_support_coord_le
    {N q k : ℕ} (hq : q.Prime)
    (x : Fin (N + 1) × Fin (N + 1))
    (hx : goldbachTypeIIAuxTensor N q k x ≠ 0) :
    (x.1.val : ℝ) ≤ goldbachSupportDegree N ∧
      (x.2.val : ℝ) ≤ goldbachSupportDegree N := by
  have hbase : goldbachTypeIIBaseTensor N x ≠ 0 := by
    intro hbase0
    apply hx
    rw [goldbachTypeIIAuxTensor_apply, hbase0]
    exact zero_pow (pow_pos hq.pos k).ne'
  exact goldbachTypeIIBaseTensor_support_coord_le x hbase

theorem goldbachTypeIIAuxTensor_structural_coord_le
    {N q k : ℕ} (hq : q.Prime)
    (x : Fin (N + 1) × Fin (N + 1))
    (hx : goldbachTypeIIAuxTensor N q k x ≠ 0) :
    (x.1.val : ℝ) ≤ goldbachStructuralDegree N q ∧
      (x.2.val : ℝ) ≤ goldbachStructuralDegree N q := by
  obtain ⟨h1, h2⟩ := goldbachTypeIIAuxTensor_support_coord_le hq x hx
  exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩

/-- The structural degree is `o(N)` for any fixed number `q` of auxiliary
residues.  The proof uses only the support-coordinate bound `N/(U_N+1) = o(N)`
and the fact that a fixed constant is eventually `≤ (e/2)*N`. -/
theorem goldbachStructuralDegree_littleO (q : ℕ) :
    ∀ e : ℝ, 0 < e → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      goldbachStructuralDegree N q ≤ e * (N : ℝ) := by
  intro e he
  have he2 : 0 < e / 2 := by positivity
  obtain ⟨Ns, hs⟩ := goldbachSupportDegree_littleO (e / 2) he2
  obtain ⟨M, hM⟩ := exists_nat_gt ((q : ℝ) / (e / 2))
  refine ⟨max Ns M, ?_⟩
  intro N hN
  have hNs : Ns ≤ N := le_trans (le_max_left Ns M) hN
  have hMN : M ≤ N := le_trans (le_max_right Ns M) hN
  have hsN := hs N hNs
  have hq_le : (q : ℝ) ≤ (e / 2) * (N : ℝ) := by
    have hMR : (q : ℝ) / (e / 2) < (M : ℝ) := hM
    have hMNr : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
    have hdiv : (q : ℝ) / (e / 2) < (N : ℝ) := lt_of_lt_of_le hMR hMNr
    have hmul := (div_lt_iff₀ he2).mp hdiv
    nlinarith
  have hhalf : (e / 2) * (N : ℝ) ≤ e * (N : ℝ) := by
    have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  unfold goldbachStructuralDegree
  apply max_le
  · exact hsN.trans hhalf
  · exact hq_le.trans hhalf

/-- Certificate constructor using only the structural degree (support
coordinates plus auxiliary residue count), with no `rawTypeII`-dependent
adjustment. -/
noncomputable def goldbachTypeIIFrobeniusCertificateStructural
    (N q k : ℕ) (hq : q.Prime) (hk : 1 ≤ k)
    (signedPairing : (Fin (N + 1) × Fin (N + 1) → ℤ) → ℝ) :
    BombieriTypeIICertificate N :=
  goldbachTypeIICertificateWithDegree N q k hq hk
    (goldbachStructuralDegree N q) (goldbachStructuralDegree_nonneg N q)
    goldbachRankModAux (goldbachRankIntegral q)
    (goldbachRankSlots_increase hq)
    signedPairing

/-- Structural certificate with the nonconstant linear dual pairing. -/
noncomputable def goldbachDualStructuralCertificate (N : ℕ) :
    BombieriTypeIICertificate N :=
  goldbachTypeIIFrobeniusCertificateStructural N 2 1
    (by norm_num : Nat.Prime 2) (by norm_num : 1 ≤ 1)
    (goldbachDualPairing N 2 1)

theorem goldbachDualStructuralCertificate_signedValue (N : ℕ) :
    (goldbachDualStructuralCertificate N).signedValue = rawTypeII N :=
  goldbachDualPairing_auxTensor (by norm_num : Nat.Prime 2)

/-- For the structural dual certificate, the gain is exactly the power-saving
size bound `|rawTypeII N| ≤ goldbachStructuralDegree N 2`. -/
theorem bombieriTypeIIGain_structuralDual_iff
    {N : ℕ} (hN : 0 < N) (hEven : Even N) :
    BombieriTypeIIGain N (goldbachDualStructuralCertificate N) ↔
      |rawTypeII N| ≤ goldbachStructuralDegree N 2 := by
  have h := bombieriTypeIIGain_iff_abs_signedValue_le_independentDegree
    hN hEven (goldbachDualStructuralCertificate N)
  rw [goldbachDualStructuralCertificate_signedValue] at h
  exact h

/-- The structural degree, rank retention, and exact dual bridge reduce the
raw Type-II estimate to the structural gain theorem. -/
theorem rawTypeII_littleO_of_structuralDualGain
    (hGain : ∀ N : ℕ, BombieriTypeIIGain N (goldbachDualStructuralCertificate N)) :
    RawTypeIILittleO := by
  let I : BombieriTypeIIInterface := {
    certificate := goldbachDualStructuralCertificate
    gain := hGain
    signed_pairing_bridge := by
      intro N _hEven
      exact goldbachDualStructuralCertificate_signedValue N
    degree_budget := by
      intro e he
      obtain ⟨N₀, hN₀⟩ := goldbachStructuralDegree_littleO 2 e he
      refine ⟨N₀, ?_⟩
      intro N hN _hEven
      change goldbachStructuralDegree N 2 ≤ e * (N : ℝ)
      exact hN₀ N hN
  }
  exact rawTypeII_littleO_of_bombieriInterface I


/-! ## M279: rank-jump does not yet force gain without a global coupling -/

/-- Integer Vandermonde matrix of the Goldbach fixed-residue rows. -/
def goldbachResiduePowerIntMatrix (q c e : ℕ) :
    Matrix (Fin q) (Fin q) ℤ :=
  Matrix.vandermonde (fun v : Fin q =>
    goldbachResiduePowerValue q c e v.val)

/-- At `q = 2`, `c = 0`, and `e > 0`, the Goldbach rank-jump determinant is
the explicit nonzero integer `2^e`.  Its log-size is `e log 2`, which is linear
in `e = m*n + 1` for large Type-II support pairs. -/
theorem goldbachResiduePowerIntMatrix_two_zero_det {e : ℕ} (he : 0 < e) :
    (goldbachResiduePowerIntMatrix 2 0 e).det = (2 : ℤ) ^ e := by
  have h0 : goldbachResiduePowerValue 2 0 e 0 = 0 := by
    unfold goldbachResiduePowerValue goldbachResidueLift
    norm_num
    exact he.ne'
  have h1 : goldbachResiduePowerValue 2 0 e 1 = (2 : ℤ) ^ e := by
    unfold goldbachResiduePowerValue goldbachResidueLift
    norm_num
  unfold goldbachResiduePowerIntMatrix
  rw [Matrix.det_fin_two]
  simp [Matrix.vandermonde, h0, h1]

/-- The unfiltered rank-jump data plus the structural degree do not by themselves
imply `BombieriTypeIIGain`: with an arbitrary signed pairing constant equal to
`N`, the gain premise holds at `ε = 1` while the structural degree is `< N`
eventually.  Thus the gain needs a genuine coupling between signed pairing and
nonvanishing, not merely the local rank/degree fields. -/
theorem localData_not_imply_bombieriGain :
    ∃ (N : ℕ) (C : BombieriTypeIICertificate N),
      Even N ∧ ¬ BombieriTypeIIGain N C := by
  obtain ⟨N0, hN0⟩ :=
    goldbachStructuralDegree_littleO 2 (1 / 2 : ℝ) (by norm_num)
  let M := max N0 1
  let N := 2 * M
  have hMpos : 1 ≤ M := le_max_right N0 1
  have hNpos : 0 < N := by omega
  have hNge : N0 ≤ N := by
    have hMN0 : N0 ≤ M := le_max_left N0 1
    omega
  have hEven : Even N := by
    refine ⟨M, ?_⟩
    simp [N, two_mul]
  have hD_le : goldbachStructuralDegree N 2 ≤ (1 / 2 : ℝ) * (N : ℝ) :=
    hN0 N hNge
  let C : BombieriTypeIICertificate N :=
    goldbachTypeIICertificateWithDegree N 2 1
      (by norm_num : Nat.Prime 2) (by norm_num : 1 ≤ 1)
      (goldbachStructuralDegree N 2) (goldbachStructuralDegree_nonneg N 2)
      goldbachRankModAux (goldbachRankIntegral 2)
      (goldbachRankSlots_increase (by norm_num : Nat.Prime 2))
      (fun _ => (N : ℝ))
  refine ⟨N, C, hEven, ?_⟩
  intro hGain
  have hCval : C.signedValue = (N : ℝ) := rfl
  have hCdeg : C.independentDegree = goldbachStructuralDegree N 2 := rfl
  have hprem : (1 : ℝ) * (N : ℝ) ≤ |C.signedValue| := by
    rw [hCval]
    have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.zero_le N
    rw [abs_of_nonneg hNnonneg]
    norm_num
  have hconc := hGain 1 (by norm_num : (0 : ℝ) < 1) hEven hprem
  rw [hCdeg] at hconc
  norm_num at hconc
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hlt : (1 / 2 : ℝ) * (N : ℝ) < (1 : ℝ) * (N : ℝ) := by
    nlinarith
  linarith

end B1B1Port.ATGTypeII

#print axioms B1B1Port.ATGTypeII.frobenius_typeII_iff
#print axioms B1B1Port.ATGTypeII.goldbach_polynomial_factor
#print axioms B1B1Port.ATGTypeII.goldbach_polynomial_vanishes_iff
#print axioms B1B1Port.ATGTypeII.incidenceTensor_slice_eq_zero_iff
#print axioms B1B1Port.ATGTypeII.incidenceTensor_slice_nonzero_iff
#print axioms B1B1Port.ATGTypeII.targetComponent_isSeparatedPure
#print axioms B1B1Port.ATGTypeII.root_sum_pow_eq
#print axioms B1B1Port.ATGTypeII.rootAveragedDetector_eq_indicator
#print axioms B1B1Port.ATGTypeII.targetComponentAt_pure
#print axioms B1B1Port.ATGTypeII.frobeniusComponentAt_not_pure
#print axioms B1B1Port.ATGTypeII.rawTypeII_of_atgInterface
#print axioms B1B1Port.ATGTypeII.geometricBlockMatrix_det_ne_zero
#print axioms B1B1Port.ATGTypeII.largeIncidenceTensor_eq_zero_iff
#print axioms B1B1Port.ATGTypeII.largeTargetTensor_pure
#print axioms B1B1Port.ATGTypeII.sum_largeTypeIIWitness
#print axioms B1B1Port.ATGTypeII.largeTypeIISystem_witness_pairing
#print axioms B1B1Port.ATGTypeII.rawTypeII_littleO_of_largeTypeIIL1Budget
#print axioms B1B1Port.ATGTypeII.intIncidenceTensor_dvd_of_incidence
#print axioms B1B1Port.ATGTypeII.largeIntIncidenceTensor_dvd_pow
#print axioms B1B1Port.ATGTypeII.padicLogHeight_le_intEntryArchHeight
#print axioms B1B1Port.ATGTypeII.tropicalLogHeight_tensorPower
#print axioms B1B1Port.ATGTypeII.tropical_signed_height_gain_fails
#print axioms B1B1Port.ATGTypeII.combinedHeight_tensorPower
#print axioms B1B1Port.ATGTypeII.combinedWeightedTypeIIHeight_tensorPower
#print axioms B1B1Port.ATGTypeII.combinedHeight_padic_lower_bound
#print axioms B1B1Port.ATGTypeII.intPadicHeight_eq_intEntryArchHeight
#print axioms B1B1Port.ATGTypeII.product_formula_largeIntIncidenceTensor
#print axioms B1B1Port.ATGTypeII.padicLogHeight_le_intPadicHeight_incidence
#print axioms B1B1Port.ATGTypeII.tropicalLogHeight_le_log_of_abs_le
#print axioms B1B1Port.ATGTypeII.intPadicHeight_le_log_of_abs_le
#print axioms B1B1Port.ATGTypeII.exists_tensorPower_combinedHeight_ge
#print axioms B1B1Port.ATGTypeII.tropicalLogHeight_budget_of_degree_control
#print axioms B1B1Port.ATGTypeII.combinedHeight_budget_of_degree_control
#print axioms B1B1Port.ATGTypeII.abs_largeTypeIIWitnessAt_le_cube
#print axioms B1B1Port.ATGTypeII.weightedTypeIITropicalHeight_budget
#print axioms B1B1Port.ATGTypeII.combinedWeightedTypeIIHeight_positive_of_large_rawTypeII
#print axioms B1B1Port.ATGTypeII.large_rawTypeII_imp_amplified_combinedWeightedTypeIIHeight
#print axioms B1B1Port.ATGTypeII.tensorSignedPairing_tensorPower
#print axioms B1B1Port.ATGTypeII.weightedTypeIISignedPairing_eq_pow
#print axioms B1B1Port.ATGTypeII.fixedCombinedTypeIIHeight_budget
#print axioms B1B1Port.ATGTypeII.fixedTypeIIHeight_budget
#print axioms B1B1Port.ATGTypeII.atgTypeIIInterface_of_fixedGain
#print axioms B1B1Port.ATGTypeII.rawTypeII_littleO_of_fixedGain
#print axioms B1B1Port.ATGTypeII.actual_incidence_gain_budget_conflict
#print axioms B1B1Port.ATGTypeII.rawTypeII_twentyFour
#print axioms B1B1Port.ATGTypeII.tensorMaxAbs_largeTypeIIWitness_twentyFour
#print axioms B1B1Port.ATGTypeII.not_fixedTypeIIHeightGain
#print axioms B1B1Port.ATGTypeII.pointwisePowerTensor_dvd_pow
#print axioms B1B1Port.ATGTypeII.zmod_pow_prime_pow_eq_self
#print axioms B1B1Port.ATGTypeII.zmod_sum_pow_prime_pow_eq_sum
#print axioms B1B1Port.ATGTypeII.fixedResidueVandermonde_det_ne_zero
#print axioms B1B1Port.ATGTypeII.fixedResidueVandermonde_det_eq_zero_mod_aux
#print axioms B1B1Port.ATGTypeII.fixedResidue_rankJump
#print axioms B1B1Port.ATGTypeII.bombieriCertificate_localMultiplicity
#print axioms B1B1Port.ATGTypeII.bombieriCertificate_residueCongruence
#print axioms B1B1Port.ATGTypeII.rawTypeII_littleO_of_bombieriInterface
#print axioms B1B1Port.ATGTypeII.bombieriTypeIIGain_iff_abs_signedValue_le_independentDegree
#print axioms B1B1Port.ATGTypeII.intIncidenceTensor_dvd_of_primePower
#print axioms B1B1Port.ATGTypeII.goldbachBaseTensorAt_dvd_of_incidence
#print axioms B1B1Port.ATGTypeII.goldbachBaseTensorAt_dvd_of_primePower
#print axioms B1B1Port.ATGTypeII.goldbachBaseTensor_dvd_of_incidence
#print axioms B1B1Port.ATGTypeII.goldbachBaseTensor_dvd_of_primePower
#print axioms B1B1Port.ATGTypeII.goldbachAuxTensor_isPointwiseRthPower
#print axioms B1B1Port.ATGTypeII.goldbachAuxTensor_dvd_pow_of_incidence
#print axioms B1B1Port.ATGTypeII.goldbachAuxTensor_dvd_pow_of_primePower
#print axioms B1B1Port.ATGTypeII.goldbachAuxTensor_residueCongruence
#print axioms B1B1Port.ATGTypeII.goldbachBaseTensorAt_twentyFour_two_four
#print axioms B1B1Port.ATGTypeII.goldbachAuxTensor_twentyFour_two_four_dvd_pow
#print axioms B1B1Port.ATGTypeII.goldbachSupportDegree_nonneg
#print axioms B1B1Port.ATGTypeII.exists_goldbachCutoff_ge
#print axioms B1B1Port.ATGTypeII.goldbachTypeIISupport_coord_le
#print axioms B1B1Port.ATGTypeII.goldbachSupportDegree_littleO
#print axioms B1B1Port.ATGTypeII.goldbachTypeIIBaseTensor_support_coord_le
#print axioms B1B1Port.ATGTypeII.goldbachTypeIIBaseTensorAt_dvd_of_incidence
#print axioms B1B1Port.ATGTypeII.goldbachTypeIIBaseTensorAt_dvd_of_primePower
#print axioms B1B1Port.ATGTypeII.goldbachTypeIIBaseTensor_dvd_of_primePower
#print axioms B1B1Port.ATGTypeII.goldbachTypeIIAuxTensor_isPointwiseRthPower
#print axioms B1B1Port.ATGTypeII.goldbachTypeIIAuxTensor_dvd_pow_of_primePower
#print axioms B1B1Port.ATGTypeII.goldbachTypeIIAuxTensor_residueCongruence
#print axioms B1B1Port.ATGTypeII.goldbachResiduePowerMatrix_det_ne_zero
#print axioms B1B1Port.ATGTypeII.goldbachResiduePowerMatrixMod_det_eq_zero
#print axioms B1B1Port.ATGTypeII.goldbachFixedResidue_rankRetention
#print axioms B1B1Port.ATGTypeII.goldbachTypeIIResidue_rankRetention
#print axioms B1B1Port.ATGTypeII.goldbachRankSlots_increase
#print axioms B1B1Port.ATGTypeII.rawTypeIIConstantPairing_apply
#print axioms B1B1Port.ATGTypeII.goldbachAdjustedDegree_nonneg
#print axioms B1B1Port.ATGTypeII.goldbachAdjustedDegree_budget
#print axioms B1B1Port.ATGTypeII.bombieriInterface_of_rawTypeII
#print axioms B1B1Port.ATGTypeII.rawTypeIILittleO_iff_nonempty_bombieriInterface
#print axioms B1B1Port.ATGTypeII.goldbachBaseTensorAt_ne_zero_of_support
#print axioms B1B1Port.ATGTypeII.largeTypeIIWitness_ne_zero_imp_auxTensor_ne_zero
#print axioms B1B1Port.ATGTypeII.goldbachDualPairing_zero
#print axioms B1B1Port.ATGTypeII.goldbachDualPairing_add
#print axioms B1B1Port.ATGTypeII.goldbachDualPairing_intSmul
#print axioms B1B1Port.ATGTypeII.goldbachDualPairing_auxTensor
#print axioms B1B1Port.ATGTypeII.goldbachDualPairing_twentyFour_nonconstant
#print axioms B1B1Port.ATGTypeII.goldbachDualCertificate_signedValue
#print axioms B1B1Port.ATGTypeII.bombieriInterface_of_rawTypeII_dual
#print axioms B1B1Port.ATGTypeII.rawTypeIILittleO_iff_nonempty_bombieriInterface_dual
#print axioms B1B1Port.ATGTypeII.goldbachStructuralDegree_nonneg
#print axioms B1B1Port.ATGTypeII.goldbachResidueCount_le_structuralDegree
#print axioms B1B1Port.ATGTypeII.goldbachTypeIIAuxTensor_support_coord_le
#print axioms B1B1Port.ATGTypeII.goldbachTypeIIAuxTensor_structural_coord_le
#print axioms B1B1Port.ATGTypeII.goldbachStructuralDegree_littleO
#print axioms B1B1Port.ATGTypeII.goldbachDualStructuralCertificate_signedValue
#print axioms B1B1Port.ATGTypeII.bombieriTypeIIGain_structuralDual_iff
#print axioms B1B1Port.ATGTypeII.rawTypeII_littleO_of_structuralDualGain
#print axioms B1B1Port.ATGTypeII.goldbachResiduePowerIntMatrix_two_zero_det
#print axioms B1B1Port.ATGTypeII.localData_not_imply_bombieriGain
