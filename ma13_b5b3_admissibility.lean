import Mathlib
import atg_type_ii
import ma10_bridge

/-!
# MA13 / B5b3: the literal selected atoms are not algebraic numbers

This file formalizes the kernel-checkable core of `ATG.md` MA13: the **literal selected-atom
admissibility obligation of MA11-B5b3 cannot be discharged for the explicit product candidate**,
because one coordinate of the reflected leg is transcendental.

The explicit product candidate of MA11.2.7 / MA12 uses the MA10 character legs

```text
a(χ) = D_χ ,  b(χ) = conj P_χ ,  a(1) = 1 ,  b(1) = 0
```

on `I = Chars ⊕ {1}`, and the MA12 changed legs `A♯`, `B♯` keep every real character — in
particular the principal character — unchanged.  The framework's `Atom`
(`Dual/Spec.lean:37`) requires a map `T : I → qbar` with `IsIntegral ℤ (T i)` for every `i`,
so the leg must be a `qbar`-valued map.  We prove:

* `Pchi_principal`: the principal-character coordinate is the reflected von Mangoldt mass
  over the units;
* `reflectedUnitMass_eq_log`: that mass is `log m_N` for an explicit positive integer `m_N`;
* `two_le_reflectedUnitProd`: `m_N ≥ 2` for every even `N ≥ 4` (Bertrand);
* `bridgeB_principal`: hence `bridgeB N (some 1) = log m_N` as a complex number;
* `no_qbar_lift_bridgeB` / `no_atom_integral_bridgeB`: **no** `T : I → qbar` can lift the
  reflected leg, and a fortiori no `T` satisfies the framework's integrality field;
* `no_separator_poly`: no nonzero integer polynomial vanishes at that coordinate, so the
  B5a minimal-polynomial separator cannot be built there either.

The only non-elementary input is the transcendence of `log m` for an integer `m ≥ 2`
(Hermite–Lindemann, a classical theorem; Baker's theorem gives the same conclusion for every
nonzero coordinate of the literal legs).  Mathlib does not contain Hermite–Lindemann, so it is
supplied as the explicit hypothesis `hT` of the last three theorems.  Everything else is
kernel-checked here.

Check with (from this directory):

```text
lake env lean ma13_b5b3_admissibility.lean
```
-/

namespace B1B1Port.MA13

open Polynomial Finset
open scoped BigOperators
open B1B1Port.MA4 B1B1Port.MA10

noncomputable section

/-! ## The principal-character coordinate of the reflected leg -/

open Classical in
/-- The reflected von Mangoldt mass over the units modulo `N`. -/
noncomputable def reflectedUnitMass (N : ℕ) : ℝ :=
  ∑ s ∈ reflectedRange N, if IsUnit (s : ZMod N) then ArithmeticFunction.vonMangoldt s else 0

open Classical in
/-- The reflected prime powers coprime to `N`. -/
def reflectedUnitSet (N : ℕ) : Finset ℕ :=
  (reflectedRange N).filter (fun s => IsUnit (s : ZMod N) ∧ IsPrimePow s)

open Classical in
/-- The integer whose logarithm is the principal-character coordinate of the reflected leg. -/
def reflectedUnitProd (N : ℕ) : ℕ := ∏ s ∈ reflectedUnitSet N, Nat.minFac s

open Classical in
/-- The principal character is `1` on units and `0` elsewhere. -/
lemma principal_apply (N : ℕ) (s : ZMod N) :
    (1 : DirichletCharacter ℂ N) s = if IsUnit s then 1 else 0 := by
  by_cases h : IsUnit s
  · rw [ite_eq_left h, MulChar.one_apply h]
  · rw [ite_eq_right h, MulChar.map_nonunit _ h]

open Classical in
/-- `P_χ` at the principal character is the reflected von Mangoldt mass over the units. -/
theorem Pchi_principal (N : ℕ) :
    Pchi N 1 = ((reflectedUnitMass N : ℝ) : ℂ) := by
  unfold Pchi reflectedUnitMass
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [principal_apply]
  by_cases h : IsUnit (s : ZMod N)
  · rw [ite_eq_left h, ite_eq_left h]
    simp
  · rw [ite_eq_right h, ite_eq_right h]
    simp

open Classical in
/-- The reflected von Mangoldt mass is the logarithm of an explicit integer. -/
theorem reflectedUnitMass_eq_log (N : ℕ) :
    reflectedUnitMass N = Real.log (reflectedUnitProd N : ℝ) := by
  unfold reflectedUnitMass reflectedUnitProd reflectedUnitSet
  have hterm : ∀ s ∈ reflectedRange N,
      (if IsUnit (s : ZMod N) then ArithmeticFunction.vonMangoldt s else 0) =
        if IsUnit (s : ZMod N) ∧ IsPrimePow s then Real.log (Nat.minFac s : ℝ) else 0 := by
    intro s _
    rw [ArithmeticFunction.vonMangoldt_apply]
    by_cases h1 : IsUnit (s : ZMod N) <;> by_cases h2 : IsPrimePow s <;>
      simp [h1, h2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Nat.cast_prod, Real.log_prod]
  intro s hs
  have hne : s ≠ 0 := by
    have hmem := (mem_reflectedRange_iff (N := N) (s := s)).mp (Finset.mem_filter.mp hs).1
    omega
  exact_mod_cast (Nat.minFac_pos s).ne'

/-! ## A prime in the reflected range -/

/-- For every even `N ≥ 4` there is a prime strictly between `N/2` and `N`. -/
theorem exists_prime_reflected (N : ℕ) (hN : 4 ≤ N) (hEven : Even N) :
    ∃ p, Nat.Prime p ∧ N / 2 < p ∧ p < N := by
  obtain ⟨p, hp, hgt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (N / 2) (by omega)
  have hN2 : 2 * (N / 2) = N := Nat.two_mul_div_two_of_even hEven
  refine ⟨p, hp, hgt, ?_⟩
  rcases lt_or_eq_of_le (hN2 ▸ hle) with hlt | rfl
  · exact hlt
  · exfalso
    have hp2 : p = 2 := hp.even_iff.mp hEven
    omega

open Classical in
/-- Such a prime is coprime to `N` and lies in `reflectedUnitSet N`. -/
theorem prime_mem_reflectedUnitSet {N p : ℕ} (hp : Nat.Prime p) (h1 : N / 2 < p) (h2 : p < N) :
    p ∈ reflectedUnitSet N := by
  have hmem : p ∈ reflectedRange N := mem_reflectedRange_iff.mpr ⟨h1, h2⟩
  have hcop : p.Coprime N := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hk
      omega
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rw [hk1, mul_one] at hk
      omega
    have hge : 2 * p ≤ p * k := by
      calc 2 * p = p * 2 := by ring
        _ ≤ p * k := Nat.mul_le_mul_left p hk2
    have hlt2 : N < 2 * p := by
      have hN2 : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
      omega
    omega
  refine Finset.mem_filter.mpr ⟨hmem, ?_, hp.isPrimePow⟩
  exact (ZMod.isUnit_iff_coprime p N).mpr hcop

/-! ## The reflected coordinate is `log` of an integer `≥ 2` -/

open Classical in
/-- `m_N ≥ 2` for every even `N ≥ 4`. -/
theorem two_le_reflectedUnitProd (N : ℕ) (hN : 4 ≤ N) (hEven : Even N) :
    2 ≤ reflectedUnitProd N := by
  obtain ⟨p, hp, h1, h2⟩ := exists_prime_reflected N hN hEven
  have hmem : p ∈ reflectedUnitSet N := prime_mem_reflectedUnitSet hp h1 h2
  have hle : ∏ s ∈ ({p} : Finset ℕ), Nat.minFac s ≤ reflectedUnitProd N := by
    refine Finset.prod_le_prod_of_subset_of_one_le
      (Finset.singleton_subset_iff.mpr hmem) ?_
    intro s _ _
    exact Nat.succ_le_of_lt (Nat.minFac_pos s)
  rw [Finset.prod_singleton, hp.minFac_eq] at hle
  exact (hp.two_le).trans hle

open Classical in
/-- The principal-character coordinate of the reflected leg is `log m_N`. -/
theorem bridgeB_principal (N : ℕ) :
    bridgeB N (some 1) = ((Real.log (reflectedUnitProd N : ℝ) : ℝ) : ℂ) := by
  rw [bridgeB, Pchi_principal, reflectedUnitMass_eq_log]
  exact Complex.conj_ofReal _

/-! ## Algebraicity transfer and the impossibility statements -/

/-- A complex number that is the cast of an algebraic real number is algebraic. -/
lemma isAlgebraic_ofReal {x : ℝ} (h : IsAlgebraic ℚ ((x : ℝ) : ℂ)) : IsAlgebraic ℚ x :=
  (isAlgebraic_algebraMap_iff (A := ℂ) RCLike.ofReal_injective).mp h

/-- The framework's `Atom.integral` field (`Dual/Spec.lean:37`), restated in the port. -/
def AtomIntegral {I : Type} (T : I → qbar) : Prop := ∀ i, IsIntegral ℤ (T i)

open Classical in
/-- **The literal reflected leg has no `qbar` lift.**  If `log m_N` is transcendental, then no
map `I → qbar` can have the coordinates of `bridgeB N`. -/
theorem no_qbar_lift_bridgeB (N : ℕ)
    (hT : Transcendental ℚ (Real.log (reflectedUnitProd N : ℝ))) :
    ¬ ∃ T : Option (DirichletCharacter ℂ N) → qbar, ∀ i, (T i : ℂ) = bridgeB N i := by
  rintro ⟨T, hT'⟩
  have hmem : (T (some 1) : ℂ) ∈ algebraicClosure ℚ ℂ := (T (some 1)).2
  have halg : IsAlgebraic ℚ (T (some 1) : ℂ) := mem_algebraicClosure_iff.mp hmem
  have hreal : IsAlgebraic ℚ (Real.log (reflectedUnitProd N : ℝ)) := by
    apply isAlgebraic_ofReal
    rw [← bridgeB_principal N, ← hT' (some 1)]
    exact halg
  exact hT hreal

open Classical in
/-- **B5b3's `qbar`-integrality obligation fails for the literal reflected leg.** -/
theorem no_atom_integral_bridgeB (N : ℕ)
    (hT : Transcendental ℚ (Real.log (reflectedUnitProd N : ℝ))) :
    ¬ ∃ T : Option (DirichletCharacter ℂ N) → qbar,
        AtomIntegral T ∧ ∀ i, (T i : ℂ) = bridgeB N i := by
  rintro ⟨T, _, hT'⟩
  exact no_qbar_lift_bridgeB N hT ⟨T, hT'⟩

open Classical in
/-- **No nonzero integer polynomial vanishes at the principal-character coordinate.**  In
particular `minpoly ℤ` and the B5a `polynomialProbe` separator cannot be built at that
coordinate. -/
theorem no_separator_poly (N : ℕ)
    (hT : Transcendental ℚ (Real.log (reflectedUnitProd N : ℝ))) (q : ℤ[X]) (hq : q ≠ 0) :
    Polynomial.aeval (reflectedUnitMass N) q ≠ 0 := by
  intro h0
  rw [reflectedUnitMass_eq_log] at h0
  apply hT
  refine ⟨q.map (algebraMap ℤ ℚ), ?_, ?_⟩
  · intro hmap0
    apply hq
    ext n
    have hc : (q.coeff n : ℚ) = 0 := by
      have h1 := congrArg (fun p : ℚ[X] => p.coeff n) hmap0
      simpa [Polynomial.coeff_map] using h1
    exact Int.cast_eq_zero.mp hc
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℝ := by
      ext n
      simp
    rw [hcomp, ← Polynomial.aeval_def]
    exact h0

open Classical in
/-- **MA13, packaged.**  Assume the classical Hermite–Lindemann consequence
`∀ m ≥ 2, log m` is transcendental over `ℚ`.  Then for every even `N ≥ 4` the literal reflected
leg of the explicit product candidate is **not** `qbar`-valued, so the framework's `Atom`
integrality field cannot be satisfied.  The reflected coordinate is `log m_N` with `m_N ≥ 2`
by `bridgeB_principal` and `two_le_reflectedUnitProd`. -/
theorem ma13_reflected_leg_not_qbar (N : ℕ) (hN : 4 ≤ N) (hEven : Even N)
    (hLW : ∀ m : ℕ, 2 ≤ m → Transcendental ℚ (Real.log (m : ℝ))) :
    ¬ ∃ T : Option (DirichletCharacter ℂ N) → qbar,
        AtomIntegral T ∧ ∀ i, (T i : ℂ) = bridgeB N i :=
  no_atom_integral_bridgeB N (hLW (reflectedUnitProd N) (two_le_reflectedUnitProd N hN hEven))

open Classical in
/-- **MA13, packaged (separator form).**  Under the same classical hypothesis, no nonzero
integer polynomial vanishes at the principal-character coordinate of the reflected leg. -/
theorem ma13_no_separator (N : ℕ) (hN : 4 ≤ N) (hEven : Even N)
    (hLW : ∀ m : ℕ, 2 ≤ m → Transcendental ℚ (Real.log (m : ℝ))) (q : ℤ[X]) (hq : q ≠ 0) :
    Polynomial.aeval (reflectedUnitMass N) q ≠ 0 :=
  no_separator_poly N (hLW (reflectedUnitProd N) (two_le_reflectedUnitProd N hN hEven)) q hq

end

#print axioms B1B1Port.MA13.Pchi_principal
#print axioms B1B1Port.MA13.reflectedUnitMass_eq_log
#print axioms B1B1Port.MA13.exists_prime_reflected
#print axioms B1B1Port.MA13.two_le_reflectedUnitProd
#print axioms B1B1Port.MA13.bridgeB_principal
#print axioms B1B1Port.MA13.no_qbar_lift_bridgeB
#print axioms B1B1Port.MA13.no_atom_integral_bridgeB
#print axioms B1B1Port.MA13.no_separator_poly
#print axioms B1B1Port.MA13.ma13_reflected_leg_not_qbar
#print axioms B1B1Port.MA13.ma13_no_separator

end B1B1Port.MA13
