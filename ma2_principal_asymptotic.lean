import Mathlib
import ma2_prime_power
import ma10_bridge

/-!
# MA2.2 C.3 — asymptotic principal-base obstruction

This file formalizes the kernel-checkable arithmetic core of `ATG.md` MA2.2 part C.3
(the paper-level five-prime construction refuting `A_{χ₀}(r) ∈ {0,±1}` for all large `N`).

The analytic prime-existence inputs (PNT for the five primes near `U^{1/4}` and
Ingham's short-interval prime theorem for the two primes `r₁, r₂`) are not available in
the pinned Mathlib; they enter through the predicate `HasPrincipalBaseConfig`.  Given such
a configuration — including its elementary five-prime value `truncatedMoebius U m = 4`
(the concrete instance `U = 10^6`, `m = 31·37·41·43·47 = 95041567` is the paper's example) —
the file proves:

* `Achi_principal_fiber`: the principal-character fiber formula for `A_{χ₀}(r)`;
* `Achi_principal_diff`: for `r₁, r₂` in the two strict windows around `N/(2m)`,
  `A_{χ₀}(r₁) - A_{χ₀}(r₂) = a_m = 4`;
* `principal_base_obstruction`: therefore not every principal-character coordinate of the
  MA2 §3 format is in `{0, ±1}`; and
* `asymptotic_principal_base_obstruction`: the eventual form under the combined PNT+Ingham
  configuration hypothesis.

The argument is independent of the character-direction no-go of MA2.2 B: it uses only the
principal-character fiber identity, the strict open-interval inequalities, and coprimality
derived from `Even N` and the non-integral quotients.  No `PairVanishes.far`, TP-cheapness,
or Type-II estimate is claimed.
-/

open scoped BigOperators
open B1B1Port.ATGTypeII B1B1Port.MA2 B1B1Port.MA10

namespace B1B1Port.MA2Asymp

noncomputable section

lemma Achi_principal_fiber (U N r : ℕ) [Fact (1 < N)] (hr : 0 < r) :
    Achi U N (1 : DirichletCharacter ℂ N) r =
      ∑ m ∈ (Finset.range (N + 1)).filter (fun m =>
        U < m ∧ U < r ∧ 2 * (m * r) < N ∧ IsUnit ((m * r : ℕ) : ZMod N)),
        (truncatedMoebius U m : ℂ) := by
  unfold Achi
  let t0 := (Finset.range (N + 1)).filter (fun m => U < m ∧ U < r ∧ 2 * (m * r) < N)
  have hbij : (∑ p ∈ (typeIIPairs U N).filter (fun p => p.2 = r),
        (truncatedMoebius U p.1 : ℂ) * (1 : DirichletCharacter ℂ N) ((p.1 * p.2 : ℕ) : ZMod N)) =
      ∑ m ∈ t0, (truncatedMoebius U m : ℂ) * (1 : DirichletCharacter ℂ N) ((m * r : ℕ) : ZMod N) := by
    apply Finset.sum_bij (fun p _ => p.1)
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hp1, hp2⟩ := hp
      rw [mem_typeIIPairs_iff] at hp1
      rw [Finset.mem_filter]
      have h2 : 2 * (p.1 * r) < N := by simpa [hp2] using hp1.2.2
      have hxlt : p.1 * r < N := by omega
      have hle : p.1 ≤ p.1 * r := by
        simpa using Nat.mul_le_mul_left p.1 hr
      exact ⟨Finset.mem_range.mpr (by omega), hp1.1, hp2 ▸ hp1.2.1, h2⟩
    · intro p hp q hq hpq
      rw [Finset.mem_filter] at hp hq
      exact Prod.ext hpq (hp.2.trans hq.2.symm)
    · intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨hmRange, hUm, hUr, h2⟩ := hm
      refine ⟨(m, r), ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨?_, rfl⟩
      exact mem_typeIIPairs_iff.mpr ⟨hUm, hUr, h2⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      simp only [hp.2]
  rw [hbij]
  have hsum : ∀ m,
      (truncatedMoebius U m : ℂ) * (1 : DirichletCharacter ℂ N) ((m * r : ℕ) : ZMod N) =
        if IsUnit ((m * r : ℕ) : ZMod N) then (truncatedMoebius U m : ℂ) else 0 := by
    intro m
    by_cases hu : IsUnit ((m * r : ℕ) : ZMod N)
    · rw [ite_eq_left hu, MulChar.one_apply hu, mul_one]
    · rw [ite_eq_right hu, MulChar.map_nonunit _ hu, mul_zero]
  have hL : (∑ m ∈ t0,
        (truncatedMoebius U m : ℂ) * (1 : DirichletCharacter ℂ N) ((m * r : ℕ) : ZMod N)) =
      ∑ m ∈ t0, if IsUnit ((m * r : ℕ) : ZMod N) then (truncatedMoebius U m : ℂ) else 0 := by
    apply Finset.sum_congr rfl
    intro m hm
    exact hsum m
  rw [hL]
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp only [t0, Finset.mem_filter, and_assoc]

lemma isUnit_natCast_mul_iff {a b N : ℕ} (hb : Nat.Coprime b N) :
    IsUnit (((a * b : ℕ) : ZMod N)) ↔ IsUnit ((a : ℕ) : ZMod N) := by
  have hbU : IsUnit ((b : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime b N).mpr hb
  rw [Nat.cast_mul, IsUnit.mul_iff, and_iff_left hbU]

lemma Achi_principal_diff
    (U N m r1 r2 : ℕ) [Fact (1 < N)]
    (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hU : U < m) (hUr1 : U < r1) (hUr2 : U < r2)
    (hcopm : Nat.Coprime m N)
    (hcop1 : Nat.Coprime r1 N) (hcop2 : Nat.Coprime r2 N)
    (h1lo : 2 * (m * r1) < N)
    (h1hi : N < 2 * ((m + 1) * r1))
    (h2lo : 2 * ((m - 1) * r2) < N)
    (h2hi : N < 2 * (m * r2)) :
    Achi U N (1 : DirichletCharacter ℂ N) r1 -
        Achi U N (1 : DirichletCharacter ℂ N) r2 =
      (truncatedMoebius U m : ℂ) := by
  rw [Achi_principal_fiber U N r1 hr1, Achi_principal_fiber U N r2 hr2]
  let P1 : ℕ → Prop := fun x =>
    U < x ∧ U < r1 ∧ 2 * (x * r1) < N ∧ IsUnit ((x * r1 : ℕ) : ZMod N)
  let P2 : ℕ → Prop := fun x =>
    U < x ∧ U < r2 ∧ 2 * (x * r2) < N ∧ IsUnit ((x * r2 : ℕ) : ZMod N)
  let S1 := (Finset.range (N + 1)).filter P1
  let S2 := (Finset.range (N + 1)).filter P2
  have hmpos : 0 < m := by omega
  have hr1ltm : r1 < r2 := by
    have h : 2 * (m * r1) < 2 * (m * r2) := lt_trans h1lo h2hi
    have h2 : (2 * m) * r1 < (2 * m) * r2 := by nlinarith
    exact (Nat.mul_lt_mul_left (by omega : 0 < 2 * m)).mp h2
  have hmemS1 : m ∈ S1 := by
    rw [Finset.mem_filter]
    have hmul : m * r1 < N := by omega
    have hmle : m ≤ m * r1 := by
      simpa using Nat.mul_le_mul_left m hr1
    refine ⟨Finset.mem_range.mpr (by omega), hU, hUr1, h1lo, ?_⟩
    rw [isUnit_natCast_mul_iff hcop1]
    exact (ZMod.isUnit_iff_coprime m N).mpr hcopm
  have hnotS2 : m ∉ S2 := by
    intro hm
    rw [Finset.mem_filter] at hm
    omega
  have hS_eq : S1 = insert m S2 := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxrange, hUx, hUr1x, h2x1, hux1⟩ := hx
      by_cases hxm : x = m
      · exact Finset.mem_insert.mpr (Or.inl hxm)
      · rw [Finset.mem_insert]
        right
        rw [Finset.mem_filter]
        have hxltm : x < m := by
          by_contra hge
          have hge' : m + 1 ≤ x := by omega
          have hxge : 2 * ((m + 1) * r1) ≤ 2 * (x * r1) := by
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_right
            exact hge'
          omega
        have hxlem1 : x ≤ m - 1 := by omega
        have h2x2 : 2 * (x * r2) < N := by
          have hmono : 2 * (x * r2) ≤ 2 * ((m - 1) * r2) := by
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_right
            exact hxlem1
          omega
        have hxu : IsUnit ((x : ℕ) : ZMod N) := (isUnit_natCast_mul_iff hcop1).mp hux1
        refine ⟨hxrange, hUx, hUr2, h2x2, ?_⟩
        exact (isUnit_natCast_mul_iff hcop2).mpr hxu
    · intro hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx2
      · exact hmemS1
      · rw [Finset.mem_filter] at hx2 ⊢
        obtain ⟨hxrange, hUx, _, h2x2, hux2⟩ := hx2
        have hxltm : x < m := by
          by_contra hge
          have hge' : m ≤ x := by omega
          have hxge : 2 * (m * r2) ≤ 2 * (x * r2) := by
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_right
            exact hge'
          omega
        have h2x1 : 2 * (x * r1) < N := by
          have hmono : 2 * (x * r1) ≤ 2 * (m * r1) := by
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_right
            exact hxltm.le
          omega
        have hxu : IsUnit ((x : ℕ) : ZMod N) := (isUnit_natCast_mul_iff hcop2).mp hux2
        refine ⟨hxrange, hUx, hUr1, h2x1, ?_⟩
        exact (isUnit_natCast_mul_iff hcop1).mpr hxu
  change (∑ x ∈ S1, (truncatedMoebius U x : ℂ)) - ∑ x ∈ S2, (truncatedMoebius U x : ℂ) =
    (truncatedMoebius U m : ℂ)
  conv_lhs =>
    rw [hS_eq]
  rw [Finset.sum_insert hnotS2]
  abel

lemma coprime_of_even_prime_bounds {N r m : ℕ}
    (hrp : r.Prime) (hr2 : 2 < r) (hEven : Even N)
    (hlo : 2 * (m * r) < N) (hhi : N < 2 * ((m + 1) * r)) :
    Nat.Coprime r N := by
  rw [hrp.coprime_iff_not_dvd]
  intro hdvd
  obtain ⟨k, rfl⟩ := hdvd
  have hrodd : ¬ 2 ∣ r := by
    rw [Nat.prime_dvd_prime_iff_eq Nat.prime_two hrp]
    omega
  rcases hEven with ⟨t, ht⟩
  have h2prod : 2 ∣ r * k := by
    refine ⟨t, ?_⟩
    rw [ht]
    omega
  have h2k : 2 ∣ k := by
    rcases (Nat.prime_two.dvd_mul).mp h2prod with h | h
    · exact absurd h hrodd
    · exact h
  obtain ⟨l, rfl⟩ := h2k
  have hlo' : (2 * r) * m < (2 * r) * l := by
    nlinarith [hlo]
  have hhi' : (2 * r) * l < (2 * r) * (m + 1) := by
    nlinarith [hhi]
  have hpos : 0 < 2 * r := by omega
  have hm_lt_l : m < l := (Nat.mul_lt_mul_left hpos).mp hlo'
  have hl_lt : l < m + 1 := (Nat.mul_lt_mul_left hpos).mp hhi'
  omega

lemma coprime_five_product {N p1 p2 p3 p4 p5 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h1 : ¬ p1 ∣ N) (h2 : ¬ p2 ∣ N) (h3 : ¬ p3 ∣ N) (h4 : ¬ p4 ∣ N) (h5 : ¬ p5 ∣ N) :
    Nat.Coprime (p1 * p2 * p3 * p4 * p5) N := by
  have c1 : Nat.Coprime p1 N := (hp1.coprime_iff_not_dvd).mpr h1
  have c2 : Nat.Coprime p2 N := (hp2.coprime_iff_not_dvd).mpr h2
  have c3 : Nat.Coprime p3 N := (hp3.coprime_iff_not_dvd).mpr h3
  have c4 : Nat.Coprime p4 N := (hp4.coprime_iff_not_dvd).mpr h4
  have c5 : Nat.Coprime p5 N := (hp5.coprime_iff_not_dvd).mpr h5
  exact ((((c1.mul_left c2).mul_left c3).mul_left c4).mul_left c5)

/-- MA2.2 C.3 principal-base obstruction, conditional on the five-prime and Ingham-window
configuration and the arithmetic value `a_m = 4`. -/
theorem principal_base_obstruction
    {U N m r1 r2 p1 p2 p3 p4 p5 : ℕ} [Fact (1 < N)]
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hm : m = p1 * p2 * p3 * p4 * p5)
    (hU4 : U < p1 * p2 * p3 * p4)
    (hEven : Even N)
    (hnot1 : ¬ p1 ∣ N) (hnot2 : ¬ p2 ∣ N) (hnot3 : ¬ p3 ∣ N)
    (hnot4 : ¬ p4 ∣ N) (hnot5 : ¬ p5 ∣ N)
    (hUr1 : U < r1) (hUr2 : U < r2)
    (hr1p : r1.Prime) (hr2p : r2.Prime) (hr1two : 2 < r1) (hr2two : 2 < r2)
    (h1lo : 2 * (m * r1) < N)
    (h1hi : N < 2 * ((m + 1) * r1))
    (h2lo : 2 * ((m - 1) * r2) < N)
    (h2hi : N < 2 * (m * r2))
    (ha_m : truncatedMoebius U m = 4) :
    ∃ r : ℕ, Achi U N (1 : DirichletCharacter ℂ N) r ≠ 0 ∧
      Achi U N (1 : DirichletCharacter ℂ N) r ≠ 1 ∧
      Achi U N (1 : DirichletCharacter ℂ N) r ≠ -1 := by
  have hcopm : Nat.Coprime m N := by
    rw [hm]
    exact coprime_five_product hp1 hp2 hp3 hp4 hp5 hnot1 hnot2 hnot3 hnot4 hnot5
  have hcop1 : Nat.Coprime r1 N := by
    apply coprime_of_even_prime_bounds hr1p hr1two hEven h1lo h1hi
  have hcop2 : Nat.Coprime r2 N := by
    have hm1 : m - 1 + 1 = m := by
      have hmpos : 0 < m := by
        have : 0 < p1 := hp1.pos
        have : 1 ≤ p1 := by omega
        have : 1 ≤ p2 := by have := hp2.two_le; omega
        have : 1 ≤ p3 := by have := hp3.two_le; omega
        have : 1 ≤ p4 := by have := hp4.two_le; omega
        have : 1 ≤ p5 := by have := hp5.two_le; omega
        nlinarith [hm]
      omega
    have h2hi' : N < 2 * ((m - 1 + 1) * r2) := by simpa [hm1] using h2hi
    exact coprime_of_even_prime_bounds hr2p hr2two hEven h2lo h2hi'
  have hUm : U < m := by
    rw [hm]
    have hle : p1 * p2 * p3 * p4 ≤ p1 * p2 * p3 * p4 * p5 := by
      simpa using Nat.le_mul_of_pos_right (p1 * p2 * p3 * p4) (by have := hp5.two_le; omega : 0 < p5)
    omega
  have hdiff : Achi U N (1 : DirichletCharacter ℂ N) r1 -
      Achi U N (1 : DirichletCharacter ℂ N) r2 = (4 : ℂ) := by
    have h := Achi_principal_diff U N m r1 r2 hr1p.pos hr2p.pos
      hUm hUr1 hUr2 hcopm hcop1 hcop2 h1lo h1hi h2lo h2hi
    rw [h, ha_m]
    norm_num
  by_contra h
  have hall : ∀ r : ℕ, Achi U N (1 : DirichletCharacter ℂ N) r = 0 ∨
      Achi U N (1 : DirichletCharacter ℂ N) r = 1 ∨
      Achi U N (1 : DirichletCharacter ℂ N) r = -1 := by
    intro r
    by_cases h0 : Achi U N (1 : DirichletCharacter ℂ N) r = 0
    · exact Or.inl h0
    · by_cases h1 : Achi U N (1 : DirichletCharacter ℂ N) r = 1
      · exact Or.inr (Or.inl h1)
      · by_cases hm1 : Achi U N (1 : DirichletCharacter ℂ N) r = -1
        · exact Or.inr (Or.inr hm1)
        · exfalso
          exact h ⟨r, h0, h1, hm1⟩
  rcases hall r1 with h1 | h1 | h1 <;> rcases hall r2 with h2 | h2 | h2 <;>
    rw [h1, h2] at hdiff <;> norm_num at hdiff

/-- Combined output of the PNT five-prime selection and Ingham's short-interval theorem in
MA2.2 C.3, together with the elementary arithmetic value `a_m = 4` for `m = p₁⋯p₅`. -/
def HasPrincipalBaseConfig (N : ℕ) : Prop :=
  ∃ U m r1 r2 p1 p2 p3 p4 p5 : ℕ,
    1 < N ∧ Even N ∧
    p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧
    p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧
    m = p1 * p2 * p3 * p4 * p5 ∧
    U < p1 * p2 * p3 * p4 ∧ p3 * p4 * p5 ≤ U ∧
    (¬ p1 ∣ N) ∧ (¬ p2 ∣ N) ∧ (¬ p3 ∣ N) ∧ (¬ p4 ∣ N) ∧ (¬ p5 ∣ N) ∧
    U < r1 ∧ U < r2 ∧ r1.Prime ∧ r2.Prime ∧ 2 < r1 ∧ 2 < r2 ∧
    2 * (m * r1) < N ∧ N < 2 * ((m + 1) * r1) ∧
    2 * ((m - 1) * r2) < N ∧ N < 2 * (m * r2) ∧
    truncatedMoebius U m = 4

/-- MA2.2 C.3 for one configuration: some principal-character coordinate `A_{χ₀}(r)` of the
MA2 §3 prime-power format is outside `{0, 1, -1}`. -/
theorem principal_base_obstruction_of_config {N : ℕ} (h : HasPrincipalBaseConfig N) :
    ∃ U r : ℕ,
      Achi U N (1 : DirichletCharacter ℂ N) r ≠ 0 ∧
      Achi U N (1 : DirichletCharacter ℂ N) r ≠ 1 ∧
      Achi U N (1 : DirichletCharacter ℂ N) r ≠ -1 := by
  rcases h with ⟨U, m, r1, r2, p1, p2, p3, p4, p5,
    hN, hEven, hp1, hp2, hp3, hp4, hp5, h12, h23, h34, h45,
    hm, hU4, hU3, hnot1, hnot2, hnot3, hnot4, hnot5,
    hUr1, hUr2, hr1p, hr2p, hr1two, hr2two,
    h1lo, h1hi, h2lo, h2hi, ha_m⟩
  have : Fact (1 < N) := ⟨hN⟩
  rcases principal_base_obstruction hp1 hp2 hp3 hp4 hp5 hm hU4 hEven
    hnot1 hnot2 hnot3 hnot4 hnot5 hUr1 hUr2 hr1p hr2p hr1two hr2two
    h1lo h1hi h2lo h2hi ha_m with ⟨r, hr⟩
  exact ⟨U, r, hr⟩

/-- **MA2.2 C.3 asymptotic form**: assuming the combined PNT+Ingham configuration exists
eventually for every even `N`, every sufficiently large `N` has a principal-character
coordinate outside `{0, ±1}`, contradicting any walk confined to `{0, ±1}`. -/
theorem asymptotic_principal_base_obstruction
    (hconfig : ∀ᶠ N in Filter.atTop, HasPrincipalBaseConfig N) :
    ∀ᶠ N in Filter.atTop, ∃ U r : ℕ,
      Achi U N (1 : DirichletCharacter ℂ N) r ≠ 0 ∧
      Achi U N (1 : DirichletCharacter ℂ N) r ≠ 1 ∧
      Achi U N (1 : DirichletCharacter ℂ N) r ≠ -1 := by
  filter_upwards [hconfig] with N hN
  exact principal_base_obstruction_of_config hN

/-- The paper's concrete five-prime product and its `a_m = 4` arithmetic slot. -/
example : (31 * 37 * 41 * 43 * 47 : ℕ) = 95041567 := by norm_num
example : 1000000 < 31 * 37 * 41 * 43 ∧ 41 * 43 * 47 ≤ 1000000 := by norm_num

end

end B1B1Port.MA2Asymp

/-! ## Axiom check -/

#print axioms B1B1Port.MA2Asymp.Achi_principal_fiber
#print axioms B1B1Port.MA2Asymp.Achi_principal_diff
#print axioms B1B1Port.MA2Asymp.principal_base_obstruction
#print axioms B1B1Port.MA2Asymp.principal_base_obstruction_of_config
#print axioms B1B1Port.MA2Asymp.asymptotic_principal_base_obstruction
