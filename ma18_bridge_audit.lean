import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerLocal
import ma10_bridge
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto


/-!
# MA18 — kernel-checked core of the `ATG-bridge` audit

This file formalizes the algebraic and arithmetic load-bearing statements of `ATG.md` MA18
(the independent audit of `ATG-bridge.tex`).  The audit itself is paper-level, and the full
tensor-rank/compression and house-bound arguments remain paper-level; here we kernel-check:

* the `N = 20` arithmetic certificate `T^×(20) = -log 3 · log 11 < -2`, `φ(20) = 8`,
  and `33·32·φ(20) = 8448`;
* the `n = 33` bridge probe `f` supported on the `1056 = 33·32` ordered `(q,p)` words;
* the exact readout identities for any `α β : ℂ`:
  `splitDot f 1 (a_r) (b_r) = -8448 · α^32 · β`,
  the zero-order values `F(Y) = -8448`, `F(a₀) = 0`,
  and `F(a₀ + tY) = -8448 · t^32 · (1 + t)`;
* the vanishing orders `0…30` at every cheap base (`a_u = 0`) and the library `PairVanishes`
  statement at `θ = 1/8`;
* the asymptotic limit in MA18 §3:
  `r² · splitDot / 8448 → -log 3 · log 11` (real form, with the explicit real atoms
  `alphaR r = (3^(1/r)-1)^(1/32)` and `betaR r = 11^(1/r)-1`);
* the MA18 budget/rate/cardinality constants, including `63^31 > 2^132` for the grouped-rank
  compression cap.

The framework-facing parts (actual rank of `S`, the matrix compression identity
`Vᵀ M(x) V = 2 x_u I₆₃`, house/integrality checks of the atom polynomials, and the full
`Probe.annihilate` clause) are recorded in MA18 as paper-level and are not restated here.
-/

open OAI.NumberTheory.Transcendence.Tensor.Dual
open Finset Polynomial Filter
open scoped Topology
open B1B1Port.MA10 B1B1Port.ATGTypeII

namespace MA18BridgeAudit

open scoped Classical

set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1000000

noncomputable section

inductive Letter : Type
  | u | q | p | z
  deriving DecidableEq

instance : Fintype Letter where
  elems := {Letter.u, Letter.q, Letter.p, Letter.z}
  complete := by intro x; cases x <;> simp

def wordOfPair (kq kp : Fin 33) : Fin 33 → Letter :=
  fun k => if k = kq then Letter.q else if k = kp then Letter.p else Letter.u

def IsBridgeWord (i : Fin 33 → Letter) : Prop :=
  ∃ kq kp : Fin 33, kq ≠ kp ∧ i = wordOfPair kq kp

lemma wordOfPair_q_iff {kq kp : Fin 33} (h : kq ≠ kp) {k : Fin 33} :
    wordOfPair kq kp k = Letter.q ↔ k = kq := by
  unfold wordOfPair
  by_cases hk : k = kq
  · subst hk; simp
  · by_cases hkp : k = kp
    · subst hkp; simp [hk]
    · simp [hk, hkp, show Letter.u ≠ Letter.q by decide]

lemma wordOfPair_p_iff {kq kp : Fin 33} (h : kq ≠ kp) {k : Fin 33} :
    wordOfPair kq kp k = Letter.p ↔ k = kp := by
  unfold wordOfPair
  by_cases hk : k = kq
  · subst hk; constructor
    · intro h1; simp at h1
    · intro h1; exact absurd h1 h
  · by_cases hkp : k = kp
    · subst hkp
      simp [hk]
    · simp [hk, hkp, show Letter.u ≠ Letter.p by decide]

lemma wordOfPair_u_iff {kq kp : Fin 33} {k : Fin 33} :
    wordOfPair kq kp k = Letter.u ↔ k ≠ kq ∧ k ≠ kp := by
  unfold wordOfPair
  by_cases hk : k = kq
  · subst hk; simp
  · by_cases hkp : k = kp
    · subst hkp; simp [hk]
    · simp [hk, hkp]

lemma wordOfPair_q {kq kp : Fin 33} (_h : kq ≠ kp) : wordOfPair kq kp kq = Letter.q := by
  simp [wordOfPair]
lemma wordOfPair_p {kq kp : Fin 33} (h : kq ≠ kp) : wordOfPair kq kp kp = Letter.p := by
  simp [wordOfPair, h.symm]
lemma wordOfPair_u {kq kp k : Fin 33} (hkq : k ≠ kq) (hkp : k ≠ kp) :
    wordOfPair kq kp k = Letter.u := by
  simp [wordOfPair, hkq, hkp]

lemma wordOfPair_ne_z {kq kp : Fin 33} {k : Fin 33} : wordOfPair kq kp k ≠ Letter.z := by
  unfold wordOfPair
  split_ifs <;> simp

lemma bridge_prod {i : Fin 33 → Letter} (h : IsBridgeWord i) (F : Letter → ℂ) :
    (∏ k : Fin 33, F (i k)) = F Letter.u ^ 31 * F Letter.q * F Letter.p := by
  obtain ⟨kq, kp, hne, rfl⟩ := h
  have hq : (Finset.univ.filter (fun k : Fin 33 => wordOfPair kq kp k = Letter.q)) = {kq} := by
    ext k; simp [wordOfPair_q_iff hne]
  have hp : (Finset.univ.filter (fun k : Fin 33 => wordOfPair kq kp k = Letter.p)) = {kp} := by
    ext k; simp [wordOfPair_p_iff hne]
  have hz : (Finset.univ.filter (fun k : Fin 33 => wordOfPair kq kp k = Letter.z)) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hk
    unfold wordOfPair at hk
    split_ifs at hk
  have hu : (Finset.univ.filter (fun k : Fin 33 => wordOfPair kq kp k = Letter.u)) =
      Finset.univ \ {kq, kp} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hk
      rw [not_or]
      constructor
      · intro hkq; subst hkq; simp [wordOfPair_q hne] at hk
      · intro hkp; subst hkp; simp [wordOfPair_p hne] at hk
    · intro hk
      rw [not_or] at hk
      exact wordOfPair_u hk.1 hk.2
  have hcardu : (Finset.univ \ ({kq, kp} : Finset (Fin 33))).card = 31 := by
    rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
    have hinter : (({kq, kp} : Finset (Fin 33)) ∩ Finset.univ) = {kq, kp} := by
      ext k; simp
    rw [hinter, Finset.card_pair hne]
  have hfib := Finset.prod_fiberwise (Finset.univ : Finset (Fin 33)) (fun k => wordOfPair kq kp k)
    (fun k => F (wordOfPair kq kp k))
  rw [← hfib]
  have hcalc : (∏ j : Letter, ∏ k ∈ Finset.univ with wordOfPair kq kp k = j,
      F (wordOfPair kq kp k)) = F Letter.u ^ 31 * F Letter.q * F Letter.p := by
    have huniv : (Finset.univ : Finset Letter) = {Letter.u, Letter.q, Letter.p, Letter.z} := by
      ext x; cases x <;> simp
    have hprod_u : (∏ k ∈ Finset.univ \ ({kq, kp} : Finset (Fin 33)),
        F (wordOfPair kq kp k)) = F Letter.u ^ 31 := by
      have hcongr : (∏ k ∈ Finset.univ \ ({kq, kp} : Finset (Fin 33)),
          F (wordOfPair kq kp k)) =
          ∏ k ∈ Finset.univ \ ({kq, kp} : Finset (Fin 33)), F Letter.u := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [Finset.mem_sdiff] at hk
        rw [wordOfPair_u]
        · intro h; exact hk.2 (by simp [h])
        · intro h; exact hk.2 (by simp [h])
      rw [hcongr, Finset.prod_const, hcardu]
    have hprod_q : (∏ k ∈ ({kq} : Finset (Fin 33)), F (wordOfPair kq kp k)) = F Letter.q := by
      rw [Finset.prod_singleton, wordOfPair_q hne]
    have hprod_p : (∏ k ∈ ({kp} : Finset (Fin 33)), F (wordOfPair kq kp k)) = F Letter.p := by
      rw [Finset.prod_singleton, wordOfPair_p hne]
    rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, hu, hq, hp, hz,
      hprod_u, hprod_q, hprod_p]
    ring
  exact hcalc

lemma isBridgeWord_wordOfPair {kq kp : Fin 33} (h : kq ≠ kp) :
    IsBridgeWord (wordOfPair kq kp) := ⟨kq, kp, h, rfl⟩

lemma wordOfPair_inj {kq kp kq' kp' : Fin 33} (h : kq ≠ kp) (h' : kq' ≠ kp') :
    wordOfPair kq kp = wordOfPair kq' kp' → kq = kq' ∧ kp = kp' := by
  intro heq
  constructor
  · have h1 := congr_fun heq kq'
    have hq' : wordOfPair kq' kp' kq' = Letter.q := wordOfPair_q h'
    have hq : wordOfPair kq kp kq' = Letter.q := by rw [h1, hq']
    have := (wordOfPair_q_iff h).mp hq
    exact this.symm
  · have h1 := congr_fun heq kp'
    have hp' : wordOfPair kq' kp' kp' = Letter.p := wordOfPair_p h'
    have hp : wordOfPair kq kp kp' = Letter.p := by rw [h1, hp']
    have := (wordOfPair_p_iff h).mp hp
    exact this.symm

noncomputable def bridgeSupport : Finset (Fin 33 → Letter) :=
  Finset.univ.filter IsBridgeWord

noncomputable def bridgeProbe (i : Fin 33 → Letter) : ℤ :=
  if IsBridgeWord i then -8 else 0

@[simp] lemma mem_bridgeSupport {i : Fin 33 → Letter} :
    i ∈ bridgeSupport ↔ IsBridgeWord i := by
  simp [bridgeSupport]

@[simp] lemma bridgeProbe_apply {i : Fin 33 → Letter} :
    bridgeProbe i = if IsBridgeWord i then -8 else 0 := rfl

lemma sum_univ_bridgeProbe_eq (g : (Fin 33 → Letter) → ℂ) :
    (∑ i : Fin 33 → Letter, (bridgeProbe i : ℂ) * g i) =
      ∑ i ∈ bridgeSupport, (-8 : ℂ) * g i := by
  have hterm : ∀ i : Fin 33 → Letter,
      (bridgeProbe i : ℂ) * g i =
        if IsBridgeWord i then (-8 : ℂ) * g i else 0 := by
    intro i
    by_cases h : IsBridgeWord i <;> simp [bridgeProbe, h]
  calc
    (∑ i : Fin 33 → Letter, (bridgeProbe i : ℂ) * g i)
        = ∑ i : Fin 33 → Letter, if IsBridgeWord i then (-8 : ℂ) * g i else 0 := by
            apply Finset.sum_congr rfl; intro i _; exact hterm i
    _ = ∑ i ∈ bridgeSupport, (-8 : ℂ) * g i := by
            rw [bridgeSupport, Finset.sum_filter]

lemma sum_bridgeProbe {g : (Fin 33 → Letter) → ℂ} :
    (∑ i : Fin 33 → Letter, (bridgeProbe i : ℂ) * g i) =
      ∑ p ∈ (Finset.univ : Finset (Fin 33)).offDiag,
        (-8 : ℂ) * g (wordOfPair p.1 p.2) := by
  rw [sum_univ_bridgeProbe_eq]
  symm
  apply Finset.sum_bij (fun (p : Fin 33 × Fin 33) _ => wordOfPair p.1 p.2)
  · intro p hp
    rw [Finset.mem_offDiag] at hp
    rw [mem_bridgeSupport]
    exact isBridgeWord_wordOfPair hp.2.2
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_offDiag] at hp1 hp2
    exact Prod.ext (wordOfPair_inj hp1.2.2 hp2.2.2 heq).1
      (wordOfPair_inj hp1.2.2 hp2.2.2 heq).2
  · intro i hi
    rw [mem_bridgeSupport] at hi
    obtain ⟨kq, kp, hne, rfl⟩ := hi
    refine ⟨(kq, kp), ?_, rfl⟩
    rw [Finset.mem_offDiag]
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
  · intro p hp
    rfl

lemma card_bridgeSupport : bridgeSupport.card = 1056 := by
  have hL : (∑ i ∈ bridgeSupport, (-8 : ℂ)) = (-8 : ℂ) * (bridgeSupport.card : ℂ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hR : (∑ p ∈ (Finset.univ : Finset (Fin 33)).offDiag, (-8 : ℂ)) =
      (-8 : ℂ) * (((Finset.univ : Finset (Fin 33)).offDiag).card : ℂ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have h1 := sum_univ_bridgeProbe_eq (fun _ => (1 : ℂ))
  have h2 := sum_bridgeProbe (g := fun _ => (1 : ℂ))
  simp only [mul_one] at h1 h2
  have hEq : (∑ i ∈ bridgeSupport, (-8 : ℂ)) =
      ∑ p ∈ (Finset.univ : Finset (Fin 33)).offDiag, (-8 : ℂ) := by
    rw [← h1, h2]
  rw [hL, hR] at hEq
  have hcard : (((Finset.univ : Finset (Fin 33)).offDiag).card : ℂ) = (1056 : ℂ) := by
    have : ((Finset.univ : Finset (Fin 33)).offDiag).card = 1056 := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast this
  rw [hcard] at hEq
  have hc : ((bridgeSupport.card : ℕ) : ℂ) = (1056 : ℂ) := by
    exact mul_left_cancel₀ (by norm_num : (-8 : ℂ) ≠ 0) hEq
  exact_mod_cast hc

lemma card_offDiag_33 : ((Finset.univ : Finset (Fin 33)).offDiag).card = 1056 := by
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]

def base0 : Letter → ℂ
  | .u => 0 | .q => 0 | .p => 1 | .z => 0

def baseR (α : ℂ) : Letter → ℂ
  | .u => α | .q => α | .p => 1 | .z => 0

def dirR (β : ℂ) : Letter → ℂ
  | .p => β | _ => 0

def targetY : Letter → ℂ
  | .z => 0 | _ => 1

def zeroDir : Letter → ℂ := fun _ => 0

lemma splitPower_bridge_zero {i : Fin 33 → Letter} (h : IsBridgeWord i)
    (a b : Letter → ℂ) :
    splitPower 33 0 a b i = a Letter.u ^ 31 * a Letter.q * a Letter.p := by
  rw [splitPower_zero]
  exact bridge_prod h a

lemma splitDot_bridge_zero (a b : Letter → ℂ) :
    splitDot bridgeProbe 0 a b = (-8448 : ℂ) * (a Letter.u ^ 31 * a Letter.q * a Letter.p) := by
  rw [splitDot_sum]
  calc
    (∑ i : Fin 33 → Letter, (bridgeProbe i : ℂ) * splitPower 33 0 a b i)
        = ∑ p ∈ (Finset.univ : Finset (Fin 33)).offDiag,
            (-8 : ℂ) * splitPower 33 0 a b (wordOfPair p.1 p.2) :=
          sum_bridgeProbe (g := fun i => splitPower 33 0 a b i)
    _ = ∑ p ∈ (Finset.univ : Finset (Fin 33)).offDiag,
            (-8 : ℂ) * (a Letter.u ^ 31 * a Letter.q * a Letter.p) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.mem_offDiag] at hp
          rw [splitPower_bridge_zero (isBridgeWord_wordOfPair hp.2.2) a b]
    _ = (-8448 : ℂ) * (a Letter.u ^ 31 * a Letter.q * a Letter.p) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_offDiag_33]
          norm_num
          ring

lemma splitPower_bridge_one {i : Fin 33 → Letter} (h : IsBridgeWord i) (α β : ℂ) :
    splitPower 33 1 (baseR α) (dirR β) i = α ^ 32 * β := by
  obtain ⟨kq, kp, hne, rfl⟩ := h
  rw [splitPower_sum_ite, Finset.powersetCard_one, Finset.sum_map]
  have hcard_diff (k : Fin 33) : (((Finset.univ : Finset (Fin 33)) \ {k}).card) = 32 := by
    rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
    have : (({k} : Finset (Fin 33)) ∩ Finset.univ) = {k} := by ext x; simp
    rw [this, Finset.card_singleton]
  have hterm (k : Fin 33) :
      (∏ j : Fin 33,
        if j ∈ ({(k : Fin 33)} : Finset (Fin 33)) then dirR β (wordOfPair kq kp j)
        else baseR α (wordOfPair kq kp j)) =
      if k = kp then α ^ 32 * β else 0 := by
    by_cases hk : k = kp
    · subst k
      rw [ite_eq_left rfl]
      rw [Finset.prod_eq_mul_prod_sdiff_singleton kp]
      · have hrest : (∏ x ∈ (Finset.univ : Finset (Fin 33)) \ {kp},
            (if x ∈ ({(kp : Fin 33)} : Finset (Fin 33)) then dirR β (wordOfPair kq kp x)
             else baseR α (wordOfPair kq kp x))) = α ^ 32 := by
          have hcongr : (∏ x ∈ (Finset.univ : Finset (Fin 33)) \ {kp},
              (if x ∈ ({(kp : Fin 33)} : Finset (Fin 33)) then dirR β (wordOfPair kq kp x)
               else baseR α (wordOfPair kq kp x))) =
              ∏ _x ∈ (Finset.univ : Finset (Fin 33)) \ {kp}, α := by
            apply Finset.prod_congr rfl
            intro x hx
            rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
            rw [ite_eq_right (by simp [Finset.mem_singleton, hx.2])]
            have hxp : wordOfPair kq kp x ≠ Letter.p := by
              intro hp
              exact hx.2 ((wordOfPair_p_iff hne).mp hp)
            have hz := wordOfPair_ne_z (kq := kq) (kp := kp) (k := x)
            cases hw : wordOfPair kq kp x <;> simp_all [baseR]
          rw [hcongr, Finset.prod_const, hcard_diff kp]
        rw [hrest, ite_eq_left (by simp), wordOfPair_p hne]
        simp [dirR]
        ring
      · intro hx
        simp at hx
    · rw [ite_eq_right hk]
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      have hkp : wordOfPair kq kp k ≠ Letter.p := by
        intro hp
        exact hk ((wordOfPair_p_iff hne).mp hp)
      rw [ite_eq_left (by simp)]
      cases hw : wordOfPair kq kp k <;> simp_all [dirR]
  calc
    (∑ k : Fin 33,
      ∏ j : Fin 33,
        if j ∈ ({(k : Fin 33)} : Finset (Fin 33)) then dirR β (wordOfPair kq kp j)
        else baseR α (wordOfPair kq kp j))
        = ∑ k : Fin 33, if k = kp then α ^ 32 * β else 0 := by
            apply Finset.sum_congr rfl
            intro k _
            exact hterm k
    _ = α ^ 32 * β := by
            rw [Finset.sum_eq_single kp]
            · simp
            · intro k _ hk; simp [hk]
            · intro hkpnot; simp at hkpnot

lemma splitPower_cheap_zero {i : Fin 33 → Letter} (h : IsBridgeWord i)
    {a b : Letter → ℂ} (hu : a Letter.u = 0) {j : ℕ} (hj : j ≤ 30) :
    splitPower 33 j a b i = 0 := by
  obtain ⟨kq, kp, hne, rfl⟩ := h
  rw [splitPower_sum_ite]
  apply Finset.sum_eq_zero
  intro s hs
  have hcardj : s.card = j := (Finset.mem_powersetCard.mp hs).2
  let Upos : Finset (Fin 33) :=
    Finset.univ.filter (fun k => wordOfPair kq kp k = Letter.u)
  have hUpos_card : Upos.card = 31 := by
    dsimp [Upos]
    have hu : (Finset.univ.filter (fun k : Fin 33 => wordOfPair kq kp k = Letter.u)) =
        Finset.univ \ {kq, kp} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hk
        rw [not_or]
        constructor
        · intro hkq; subst hkq; simp [wordOfPair_q hne] at hk
        · intro hkp; subst hkp; simp [wordOfPair_p hne] at hk
      · intro hk
        rw [not_or] at hk
        exact wordOfPair_u hk.1 hk.2
    rw [hu, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
    have hinter : (({kq, kp} : Finset (Fin 33)) ∩ Finset.univ) = {kq, kp} := by ext x; simp
    rw [hinter, Finset.card_pair hne]
  have hnotsub : ¬ Upos ⊆ s := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [hUpos_card, hcardj] at hle
    omega
  rw [not_subset] at hnotsub
  obtain ⟨k, hkU, hks⟩ := hnotsub
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  rw [ite_eq_right (by simpa using hks)]
  have hku : wordOfPair kq kp k = Letter.u := by
    simpa [Upos] using hkU
  rw [hku, hu]

lemma splitDot_bridge_cheap_zero {a b : Letter → ℂ} (hu : a Letter.u = 0)
    {j : ℕ} (hj : j ≤ 30) :
    splitDot bridgeProbe j a b = 0 := by
  rw [splitDot_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : IsBridgeWord i
  · rw [bridgeProbe_apply, ite_eq_left h,
      splitPower_cheap_zero h hu hj, mul_zero]
  · rw [bridgeProbe_apply, ite_eq_right h, Int.cast_zero, zero_mul]

lemma pairVanishes_cheap_base {a b : Letter → ℂ} (hu : a Letter.u = 0) :
    PairVanishes bridgeProbe (1 / 8 : ℝ) a b := by
  intro j hj
  apply splitDot_bridge_cheap_zero hu
  have hjle : (j : ℝ) ≤ 33 / 8 := by
    calc (j : ℝ) ≤ (1 / 8 : ℝ) * 33 := hj
      _ = 33 / 8 := by norm_num
  have hj4 : j ≤ 4 := by
    by_contra h
    have h5 : 5 ≤ j := by omega
    have h5r : (5 : ℝ) ≤ j := by exact_mod_cast h5
    norm_num at hjle
    linarith
  omega

lemma splitDot_bridge_one (α β : ℂ) :
    splitDot bridgeProbe 1 (baseR α) (dirR β) = (-8448 : ℂ) * α ^ 32 * β := by
  rw [splitDot_sum]
  calc
    (∑ i : Fin 33 → Letter, (bridgeProbe i : ℂ) * splitPower 33 1 (baseR α) (dirR β) i)
        = ∑ p ∈ (Finset.univ : Finset (Fin 33)).offDiag,
            (-8 : ℂ) * splitPower 33 1 (baseR α) (dirR β) (wordOfPair p.1 p.2) :=
          sum_bridgeProbe (g := fun i => splitPower 33 1 (baseR α) (dirR β) i)
    _ = ∑ p ∈ (Finset.univ : Finset (Fin 33)).offDiag,
            (-8 : ℂ) * (α ^ 32 * β) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.mem_offDiag] at hp
          rw [splitPower_bridge_one (isBridgeWord_wordOfPair hp.2.2) α β]
    _ = (-8448 : ℂ) * α ^ 32 * β := by
          rw [Finset.sum_const, nsmul_eq_mul, card_offDiag_33]
          norm_num
          ring

lemma splitDot_bridge_zero_target :
    splitDot bridgeProbe 0 targetY zeroDir = (-8448 : ℂ) := by
  rw [splitDot_bridge_zero]
  simp [targetY]

lemma splitDot_bridge_zero_affine (t : ℂ) :
    splitDot bridgeProbe 0 (fun l => base0 l + t * targetY l) zeroDir =
      (-8448 : ℂ) * t ^ 32 * (1 + t) := by
  rw [splitDot_bridge_zero]
  simp [base0, targetY]
  ring

/-! ## MA18 §2: the arithmetic certificate at `N = 20` -/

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

lemma totient_20 : Nat.totient 20 = 8 := by decide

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
    ite_eq_right (by decide : ¬ Nat.Coprime 16 20),
    ite_eq_right (by decide : ¬ Nat.Coprime 14 20),
    ite_eq_right (by decide : ¬ Nat.Coprime 12 20),
    ite_eq_right (by decide : ¬ Nat.Coprime 14 20),
    ite_eq_left (by decide : Nat.Coprime 11 20),
    ite_eq_right (by decide : ¬ Nat.Coprime 12 20),
    truncatedMoebius_one_three,
    ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 3),
    ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 11)]
  push_cast
  ring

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

lemma bridge_constant_8448 : 33 * 32 * Nat.totient 20 = 8448 := by
  rw [totient_20]

lemma budget_constant_3396 : 33 * 102 + 3 + 31 - 4 = 3396 := by norm_num

lemma rate_test_bridge : 2 * (600 : ℝ) * (1 / 8 : ℝ) + 400 * Real.sqrt (1 / 8 : ℝ) < 300 := by
  have hsqrt : Real.sqrt (1 / 8 : ℝ) = Real.sqrt 2 / 4 := by
    have h : (1 / 8 : ℝ) = (Real.sqrt 2 / 4) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have h2 : Real.sqrt 2 < 3 / 2 := by
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith

lemma tendsto_nat_mul_rpow_sub_one (x : ℝ) (hx : 0 < x) :
    Tendsto (fun r : ℕ => (r : ℝ) * (x ^ (1 / (r : ℝ)) - 1)) atTop (𝓝 (Real.log x)) := by
  have hp : Tendsto (fun r : ℕ => ((r : ℝ)⁻¹)) atTop (𝓝[>] (0 : ℝ)) := by
    simpa only [Function.comp_def] using
      (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (tendsto_rpow_sub_one_log hx).comp hp
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with r hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  change ((r : ℝ)⁻¹)⁻¹ * (x ^ ((r : ℝ)⁻¹) - 1) =
    (r : ℝ) * (x ^ (1 / (r : ℝ)) - 1)
  rw [inv_inv, one_div]

def alphaR (r : ℕ) : ℝ :=
  ((3 : ℝ) ^ (1 / (r : ℝ)) - 1) ^ (1 / 32 : ℝ)

def betaR (r : ℕ) : ℝ :=
  (11 : ℝ) ^ (1 / (r : ℝ)) - 1

lemma alphaR_pow_32 {r : ℕ} (hr : 0 < r) :
    alphaR r ^ 32 = (3 : ℝ) ^ (1 / (r : ℝ)) - 1 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hx : (1 : ℝ) ≤ (3 : ℝ) ^ (1 / (r : ℝ)) := by
    apply Real.one_le_rpow (by norm_num)
    positivity
  have hnonneg : 0 ≤ (3 : ℝ) ^ (1 / (r : ℝ)) - 1 := by linarith
  rw [alphaR, ← Real.rpow_natCast]
  rw [← Real.rpow_mul hnonneg]
  norm_num

lemma ma18_readout_limit :
    Tendsto (fun r : ℕ =>
      -((r : ℝ) ^ 2 * ((3 : ℝ) ^ (1 / (r : ℝ)) - 1) *
        ((11 : ℝ) ^ (1 / (r : ℝ)) - 1))) atTop
      (𝓝 (-(Real.log 3 * Real.log 11))) := by
  have h3 := tendsto_nat_mul_rpow_sub_one 3 (by norm_num)
  have h11 := tendsto_nat_mul_rpow_sub_one 11 (by norm_num)
  have hprod : Tendsto (fun r : ℕ =>
      ((r : ℝ) * ((3 : ℝ) ^ (1 / (r : ℝ)) - 1)) *
      ((r : ℝ) * ((11 : ℝ) ^ (1 / (r : ℝ)) - 1))) atTop
      (𝓝 (Real.log 3 * Real.log 11)) := h3.mul h11
  have hneg := hprod.neg
  refine hneg.congr' ?_
  filter_upwards with r
  ring

lemma ma18_splitDot_real {r : ℕ} (hr : 0 < r) :
    splitDot bridgeProbe 1 (baseR (alphaR r : ℂ)) (dirR (betaR r : ℂ)) =
      (((-8448 : ℝ) * ((3 : ℝ) ^ (1 / (r : ℝ)) - 1) * betaR r : ℝ) : ℂ) := by
  rw [splitDot_bridge_one]
  have hα : (alphaR r : ℂ) ^ 32 = (((3 : ℝ) ^ (1 / (r : ℝ)) - 1 : ℝ) : ℂ) := by
    exact_mod_cast alphaR_pow_32 hr
  rw [hα]
  push_cast
  ring

lemma splitDot_bridge_zero_target_ne_zero :
    splitDot bridgeProbe 0 targetY zeroDir ≠ 0 := by
  rw [splitDot_bridge_zero_target]
  norm_num

lemma splitDot_bridge_zero_base0 :
    splitDot bridgeProbe 0 base0 zeroDir = 0 := by
  rw [splitDot_bridge_zero]
  simp [base0]

lemma card_letter_bridge : Fintype.card Letter = 4 := by decide

lemma exp_Fn_bridge : Real.exp ((Real.log 8 / 33) * 33) = 8 := by
  have h : (Real.log 8 / 33 : ℝ) * 33 = Real.log 8 := by field_simp
  rw [h, Real.exp_log (by norm_num)]

lemma grouped_rank_cap_eq : (2 : ℕ) ^ 132 = 16 ^ 33 := by norm_num

lemma compression_rank_gap : (2 : ℕ) ^ 132 < 63 ^ 31 := by norm_num

end
end MA18BridgeAudit

/-! ## Axiom check -/

#print axioms MA18BridgeAudit.unitTypeII_20
#print axioms MA18BridgeAudit.unitTypeII_20_lt
#print axioms MA18BridgeAudit.splitDot_bridge_one
#print axioms MA18BridgeAudit.splitDot_bridge_zero_target
#print axioms MA18BridgeAudit.splitDot_bridge_zero_affine
#print axioms MA18BridgeAudit.pairVanishes_cheap_base
#print axioms MA18BridgeAudit.ma18_readout_limit
#print axioms MA18BridgeAudit.ma18_splitDot_real
#print axioms MA18BridgeAudit.compression_rank_gap
