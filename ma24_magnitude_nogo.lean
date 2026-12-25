import Mathlib
import ma10_bridge
import ma20_literal_encoding
import ma20_literal_valuation
import ma20_literal_rate
import ma23_corr_encoding
import ma18_bridge_audit
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Proof

/-!
# MA24 Item 167: no magnitude bridge under the Item 160 valuation (scale invariance)

This file closes the node `pressure-magnitude-literal-no-go` (Item 167) of `ATG.json`.  The
ingredients recorded there were already kernel-checked (`ma20_literal_valuation.lean`:
`pressure_scaleCoeff_literalAV`, `scaleCoeff_sector`; `ma23_corr_encoding.lean`:
`corrArray_scalable`, `corrArrayOf_scaleCoeff`), but the no-go statement itself was not
formalized.  It is formalized here, against the (E) interface delivered by MA23.

* **Part 1 — the scale-invariance core.**  For every price `p` over `literalAV`, every array `a`
  and every functional `F` that is homogeneous of degree `n ≥ 1` in the coefficients with
  `F a ≠ 0`, some nonzero scaling of the coefficients leaves the pressure unchanged and makes
  `‖F‖` larger than any prescribed bound (`exists_scaleCoeff_homogeneous_gt`).  The instances are
  the sector value `a ↦ a.sector n d z` (`exists_scaleCoeff_sector_gt`, and
  `exists_scaleCoeff_sector_gt_of_pressure_le` with the contraction hypothesis retained), the MA23
  signed sector sum (`sectorSum_scaleCoeff`) and the split-power form (`splitDot_scale`,
  `sign_normalized_bridge_scale`).  The comparison form `b.pressure p ≤ a.pressure p + η` is
  invariant as well (`scaleCoeff_pressure_le_add_iff`), so the argument covers both forms of (C).

* **Part 2 — the (E) interface as a scale-closed class.**  `EncodesAt v n d z a` says that the
  sector value of `a` at `(n, d, z)` is a nonzero multiple of `v`; `CorrEncodes U N a` is the
  instance `v = φ(N)·T^×(U,N)` at the one-copy sector `(1, corrDeg, corrSectorOne)` of the MA23
  encodings.  Both are closed under nonzero coefficient scaling, and the MA23 encodings
  `corrArray U N` and `nCorrArray U N n` (`n ≥ 2`) belong to the class.

* **Part 3 — the no-go.**  `MagnitudeBridge 𝓔 p n d z δ B` is the statement "on every member of the
  class `𝓔`, the pressure bound `-δ` bounds the encoded magnitude by `B`".
  `not_magnitudeBridge_of_scale_closed` proves that no scale-closed class containing one array with
  `pressure ≤ -δ` and nonzero sector value admits such a bridge, and `not_bounded_on_pressure_le`
  is the sharper form: no function of the pressure alone, bounded on the contraction region, can
  bound the encoded magnitude.  `not_bounded_of_scale_invariant` is the general principle: no
  property of arrays that is invariant under nonzero coefficient scaling can bound the magnitude of
  a nonzero sector value, so the pressure bounds of (C) may be replaced by any scale-invariant side
  hypotheses.  `not_corrMagnitudeBridge_of_contracting` is the instance for the (E) interface.

* **Part 4 — the class is not vacuous on the contraction side.**  For every `δ > 0` the class
  contains an encoding with pressure `≤ -δ` (`exists_corrEncodes_pressure_le`): `corrArrayWithScore
  U N δ` is the MA23 correlation array with the score `-δ·(row degree + tap degree)`, and its
  pressure is exactly `-2δ` (`corrArrayWithScore_pressure_eq`).  Hence `not_corrMagnitudeBridge` is
  unconditional in `ε` and needs no encoding to be supplied by (C), and
  `not_corrMagnitudeBridge_20` is the concrete instance at `N = 20`, using the MA18 certificate
  `T^×(20) < -2`; `not_corrMagnitudeBridge_uniform` is the resulting refutation of the uniform form
  of (M) over all even `N`.  The same witness shows that a (M)-statement whose *conclusion* is the
  estimate itself has no content: its hypothesis is satisfiable for every `N` and every `δ > 0`, so
  it is equivalent to the estimate (`corrMagnitudeBridge_imp_estimate`).

* **Part 5 — the normalization that escapes the no-go.**  `CorrEncodesNormalized U N` fixes the
  sector value exactly (`κ = 1`).  It contains `corrArray U N` but is not scale-closed: if `a` and
  `scaleCoeff a c` are both normalized and the correlation is nonzero, then `c = 1`
  (`normalized_scaleCoeff_eq_one`).  More generally, a class all of whose members have a
  coefficient equal to `1` is not scale-closed (`not_scale_closed_of_coeff_eq_one`).  This is the
  precise content of "for any future encoding that normalizes a coefficient and thereby forbids
  scaling, the no-go must be re-checked".

* **Part 6 — the `n`-copy encoding.**  Scaling the legs of the `n`-copy encoding by `c` scales its
  coefficient by `c^n` (`nCorrArrayOf_scaleCoeff`, the `n`-copy analogue of
  `corrArrayOf_scaleCoeff`), and the `n`-copy encoding is scalable (`nCorrArray_scalable`).

Scope.  The no-go is about a bound on the *encoded magnitude* — the sector value, or any
coefficient-homogeneous quantity — as a function of the pressure.  A statement of the literal form
"pressure `≤ -δ` implies `|T^×(N)| ≤ ε·N`" is not refuted by scaling, because its conclusion does
not mention the encoding; but by Part 4 its hypothesis is satisfiable by a free choice of score for
every `N`, so such a statement is the estimate itself and not a bridge.  What the no-go does not
cover: encodings that normalize a coefficient (Part 5), absolute values whose price is not
scale-blind (Item 168), and bridges that use a second, archimedean size input or the arithmetic of
the coefficients rather than the pressure alone (Item 169).

What is **not** claimed: no strictly contracting comparison (Item 165), no magnitude bridge for a
normalized encoding or for a magnitude-sensitive valuation (Items 168–169), no Type-II estimate.
As in Items 160–161 and 164 the statements that quantify over `p : PlanePrice literalAV` are
conditional on the existence of such a price; none is constructed in the repository.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
open B1B1Port.ATGTypeII B1B1Port.MA10 B1B1Port.MA20 B1B1Port.MA4 B1B1Port.MA23

namespace B1B1Port.MA24

noncomputable section
open scoped Classical

/-! ## Part 1: the scale-invariance core -/

/-- Uniformly scaling the coefficients of an array by `c ≠ 0` leaves its pressure unchanged, for
every price over the Item 160 valuation. -/
theorem scaleCoeff_pressure {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a : Graded ℂ L X I) {c : ℂ} (hc : c ≠ 0) :
    (scaleCoeff a c).pressure p = a.pressure p :=
  pressure_scaleCoeff_literalAV p a hc

/-- Scaling the coefficients leaves every other datum of the array — score, placements and label
view — unchanged.  So any side hypothesis of a (M)-statement that reads only those data is
scale-invariant as well. -/
@[simp] lemma scaleCoeff_coeff {L X I : Type} (a : Graded ℂ L X I) (c : ℂ) (l : L) (d : Deg X I) :
    (scaleCoeff a c).coeff l d = c * a.coeff l d := rfl

@[simp] lemma scaleCoeff_score {L X I : Type} (a : Graded ℂ L X I) (c : ℂ) :
    (scaleCoeff a c).score = a.score := rfl

@[simp] lemma scaleCoeff_row {L X I : Type} (a : Graded ℂ L X I) (c : ℂ) :
    (scaleCoeff a c).row = a.row := rfl

@[simp] lemma scaleCoeff_tap {L X I : Type} (a : Graded ℂ L X I) (c : ℂ) :
    (scaleCoeff a c).tap = a.tap := rfl

@[simp] lemma scaleCoeff_label {L X I : Type} (a : Graded ℂ L X I) (c : ℂ) :
    (scaleCoeff a c).label = a.label := rfl

/-- So every pressure bound is inherited by the scaled array. -/
theorem scaleCoeff_pressure_le_iff {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a : Graded ℂ L X I) {c : ℂ} (hc : c ≠ 0) (e : EReal) :
    (scaleCoeff a c).pressure p ≤ e ↔ a.pressure p ≤ e := by
  rw [scaleCoeff_pressure p a hc]

/-- The comparison form of (C), `b.pressure p ≤ a.pressure p + η`, is scale-invariant as well. -/
theorem scaleCoeff_pressure_le_add_iff {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a b : Graded ℂ L X I) {c : ℂ} (hc : c ≠ 0) (η : ℝ) :
    (scaleCoeff b c).pressure p ≤ (scaleCoeff a c).pressure p + η ↔
      b.pressure p ≤ a.pressure p + η := by
  rw [scaleCoeff_pressure p b hc, scaleCoeff_pressure p a hc]

/-- **The pressure does not bound a coefficient-homogeneous quantity.**  Let `F` be homogeneous of
degree `n ≥ 1` in the coefficients of an array, with `F a ≠ 0`.  For every price over `literalAV`
and every `B`, some nonzero scaling of the coefficients leaves the pressure unchanged and makes
`‖F‖` larger than `B`. -/
theorem exists_scaleCoeff_homogeneous_gt {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (F : Graded ℂ L X I → ℂ) {n : ℕ} (hn : 0 < n)
    (hhom : ∀ (a : Graded ℂ L X I) (c : ℂ), F (scaleCoeff a c) = c ^ n * F a)
    (a : Graded ℂ L X I) (hF : F a ≠ 0) (B : ℝ) :
    ∃ c : ℂ, c ≠ 0 ∧ (scaleCoeff a c).pressure p = a.pressure p ∧ B < ‖F (scaleCoeff a c)‖ := by
  have hv : 0 < ‖F a‖ := norm_pos_iff.mpr hF
  let t : ℝ := max 1 ((B + 1) / ‖F a‖)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht2 : (B + 1) / ‖F a‖ ≤ t := le_max_right _ _
  have ht0 : 0 ≤ t := by linarith
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hB : B + 1 ≤ t * ‖F a‖ := by
    have h3 : ((B + 1) / ‖F a‖) * ‖F a‖ = B + 1 := by
      rw [mul_comm]
      exact mul_div_cancel₀ (B + 1) hv.ne'
    have h4 : ((B + 1) / ‖F a‖) * ‖F a‖ ≤ t * ‖F a‖ :=
      mul_le_mul_of_nonneg_right ht2 hv.le
    linarith
  have htn : t ≤ t ^ n := by
    simpa using pow_le_pow_right₀ ht1 hn
  refine ⟨(t : ℂ), htc, scaleCoeff_pressure p a htc, ?_⟩
  rw [hhom a (t : ℂ), norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
  have h6 : t * ‖F a‖ ≤ t ^ n * ‖F a‖ := mul_le_mul_of_nonneg_right htn hv.le
  linarith

/-- **The pressure does not bound the magnitude of a sector value.**  For every price over
`literalAV`, every array `a`, every nonzero sector `(n, d, z)` and every `B`, some nonzero scaling
of the coefficients leaves the pressure unchanged and makes that sector value larger than `B`. -/
theorem exists_scaleCoeff_sector_gt {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a : Graded ℂ L X I) {n : ℕ} (hn : 0 < n) (d : Deg X I)
    (z : (Fin n → L) × Word n d) (hsec : a.sector n d z ≠ 0) (B : ℝ) :
    ∃ c : ℂ, c ≠ 0 ∧ (scaleCoeff a c).pressure p = a.pressure p ∧
      B < ‖(scaleCoeff a c).sector n d z‖ :=
  exists_scaleCoeff_homogeneous_gt p (fun b => b.sector n d z) hn
    (fun b c => scaleCoeff_sector b c n d z) a hsec B

/-- The same, with the contraction hypothesis `a.pressure p ≤ -δ` retained by the scaled array. -/
theorem exists_scaleCoeff_sector_gt_of_pressure_le {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a : Graded ℂ L X I) {n : ℕ} (hn : 0 < n) (d : Deg X I)
    (z : (Fin n → L) × Word n d) (hsec : a.sector n d z ≠ 0) {δ : ℝ}
    (hpress : a.pressure p ≤ -δ) (B : ℝ) :
    ∃ c : ℂ, c ≠ 0 ∧ (scaleCoeff a c).pressure p ≤ -δ ∧
      B < ‖(scaleCoeff a c).sector n d z‖ := by
  obtain ⟨c, hc, hpres, hgt⟩ := exists_scaleCoeff_sector_gt p a hn d z hsec B
  exact ⟨c, hc, (scaleCoeff_pressure_le_iff p a hc (-δ)).mpr hpress, hgt⟩

/-- The MA23 signed sector sum is homogeneous of degree `n` in the coefficients. -/
theorem sectorSum_scaleCoeff {L X I : Type} [Fintype L] {n : ℕ} (a : Graded ℂ L X I)
    (w : (Fin n → L) → ℤ) (d : Deg X I) (c : ℂ) :
    sectorSum (scaleCoeff a c) w d = c ^ n * sectorSum a w d := by
  unfold sectorSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [scaleCoeff_sector]
  ring

/-- For the Item 159 array and the MA10 sign probe, scaling the legs by `c` multiplies the signed
sector sum `n(n−1)·φ(N)·T^×(U,N)` by `c^n`. -/
theorem sectorSum_literalCharArray_scaleCoeff (U N n : ℕ) [Fact (1 < N)] (c : ℂ) :
    sectorSum (scaleCoeff (literalCharArray U N) c) (signProbe (charSign N) n) (splitDeg n) =
      c ^ n * ((n * (n - 1) : ℂ) * (N.totient : ℂ) * (unitTypeIIAt U N : ℂ)) := by
  rw [sectorSum_scaleCoeff, sectorSum_literalCharArray]

/-- Scaling both legs by `c` scales the split power by `c^n`. -/
lemma splitPower_scale {I R : Type} [CommSemiring R] (n j : ℕ) (c : R) (a b : I → R)
    (i : Fin n → I) :
    splitPower n j (fun l => c * a l) (fun l => c * b l) i = c ^ n * splitPower n j a b i := by
  classical
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hcard : s.card = j := (Finset.mem_powersetCard.mp hs).2
  have hcard' : (Finset.univ \ s).card = n - j := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
  have hjn : j ≤ n := by
    rw [← hcard]
    simpa using Finset.card_le_univ s
  have hpow : c ^ n = c ^ j * c ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjn]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    hcard, hcard', hpow]
  ring

/-- So the split-power pairing is homogeneous of degree `n` in the two legs. -/
theorem splitDot_scale {I R : Type} [Fintype I] [CommRing R] {n : ℕ} (f : (Fin n → I) → ℤ)
    (j : ℕ) (c : R) (a b : I → R) :
    splitDot f j (fun l => c * a l) (fun l => c * b l) = c ^ n * splitDot f j a b := by
  unfold splitDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [splitPower_scale]
  ring

/-- Scaling the two bridge legs by `c` multiplies the `n`-copy bridge value
`n(n−1)·φ(N)·T^×(U,N)` by `c^n`. -/
theorem sign_normalized_bridge_scale (U N n : ℕ) [Fact (1 < N)] (c : ℂ) :
    splitDot (signProbe (charSign N) n) 1 (fun l => c * bridgeA U N l)
        (fun l => c * bridgeB N l) =
      c ^ n * ((n * (n - 1) : ℂ) * (N.totient : ℂ) * (unitTypeIIAt U N : ℂ)) := by
  rw [splitDot_scale, sign_normalized_bridge]

/-! ## Part 2: the (E) interface as a scale-closed class -/

/-- An encoding of `v` at the sector `(n, d, z)`: the sector value is a nonzero multiple of `v`.
This is the shape of the (E) interface — a sector value that determines the encoded quantity. -/
def EncodesAt {L X I : Type} (v : ℂ) (n : ℕ) (d : Deg X I) (z : (Fin n → L) × Word n d)
    (a : Graded ℂ L X I) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ a.sector n d z = κ * v

/-- **Scale-closure.**  A nonzero coefficient scaling of an encoding is an encoding, with the same
multiplier `v` and the scaling constant absorbed into `κ`. -/
theorem encodesAt_scaleCoeff {L X I : Type} (v : ℂ) (n : ℕ) (d : Deg X I)
    (z : (Fin n → L) × Word n d) (a : Graded ℂ L X I) (ha : EncodesAt v n d z a)
    {c : ℂ} (hc : c ≠ 0) : EncodesAt v n d z (scaleCoeff a c) := by
  obtain ⟨κ, hκ, h⟩ := ha
  refine ⟨c ^ n * κ, mul_ne_zero (pow_ne_zero n hc) hκ, ?_⟩
  rw [scaleCoeff_sector, h]
  ring

/-- An encoding determines the encoded value: if the encoded value is nonzero, so is the sector
value. -/
theorem EncodesAt.sector_ne_zero {L X I : Type} {v : ℂ} {n : ℕ} {d : Deg X I}
    {z : (Fin n → L) × Word n d} {a : Graded ℂ L X I} (ha : EncodesAt v n d z a) (hv : v ≠ 0) :
    a.sector n d z ≠ 0 := by
  obtain ⟨κ, hκ, h⟩ := ha
  rw [h]
  exact mul_ne_zero hκ hv

/-- The quantity encoded by the Item 164 correlation encoding: `φ(N)·T^×(U,N)`. -/
def corrValue (U N : ℕ) : ℂ := (N.totient : ℂ) * (unitTypeIIAt U N : ℂ)

/-- **The (E) interface.**  An array whose one-copy sector at the correlation degree `corrDeg` is a
nonzero multiple of `φ(N)·T^×(U,N)`.  The MA23 encodings `corrArray U N` (`κ = 1`) and
`nCorrArray U N n` (`κ = n(n−1)`) are the instances. -/
def CorrEncodes (U N : ℕ) (a : Graded ℂ Unit Unit Unit) : Prop :=
  EncodesAt (corrValue U N) 1 corrDeg corrSectorOne a

theorem corrEncodes_scaleCoeff (U N : ℕ) (a : Graded ℂ Unit Unit Unit) (ha : CorrEncodes U N a)
    {c : ℂ} (hc : c ≠ 0) : CorrEncodes U N (scaleCoeff a c) :=
  encodesAt_scaleCoeff (corrValue U N) 1 corrDeg corrSectorOne a ha hc

/-- The correlation is nonzero as soon as `T^×(U,N)` is nonzero and `N > 1`. -/
theorem corrValue_ne_zero (U N : ℕ) (hN : 1 < N) (hT : unitTypeIIAt U N ≠ 0) :
    corrValue U N ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne')
    (Complex.ofReal_ne_zero.mpr hT)

/-- At the canonical cutoff the encoded quantity is `φ(N)·(rawTypeII N − nonUnitTypeII N)`, so by
MA21.1 a bridge for it is a bridge for Problem B. -/
theorem corrValue_cutU (N : ℕ) [Fact (1 < N)] :
    corrValue (cutU N) N = (N.totient : ℂ) * ((rawTypeII N - nonUnitTypeII N : ℝ) : ℂ) := by
  have h1 := corrArray_sector (cutU N) N corrSectorOne
  have h2 := corrArray_sector_rawTypeII N corrSectorOne
  rw [corrValue]
  exact h1.symm.trans h2

/-- The MA23 correlation array is an (E)-encoding. -/
theorem corrArray_encodes (U N : ℕ) [Fact (1 < N)] : CorrEncodes U N (corrArray U N) := by
  unfold CorrEncodes EncodesAt
  refine ⟨1, one_ne_zero, ?_⟩
  rw [corrArray_sector U N corrSectorOne, corrValue]
  ring

/-- So is the MA23 `n`-copy correlation array, for `n ≥ 2`. -/
theorem nCorrArray_encodes (U N n : ℕ) [Fact (1 < N)] (hn : 2 ≤ n) :
    CorrEncodes U N (nCorrArray U N n) := by
  unfold CorrEncodes EncodesAt
  refine ⟨(n * (n - 1) : ℂ), ?_, ?_⟩
  · have h : (n * (n - 1) : ℕ) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hcast : (n * (n - 1) : ℂ) = ((n * (n - 1) : ℕ) : ℂ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast]
    exact Nat.cast_ne_zero.mpr h
  · rw [nCorrArray_sector U N n corrSectorOne, corrValue]
    ring

/-! ## Part 3: the no-go -/

/-- **A magnitude bridge for a class of encodings**: on every member of the class `𝓔`, the
contraction hypothesis `a.pressure p ≤ -δ` bounds the magnitude of the encoded sector value by `B`.
This is the form a (M)-theorem must take: the calculus supplies a pressure inequality, and the
arithmetic needs a bound on the encoded quantity. -/
def MagnitudeBridge {L X I : Type} [Finite L] [Finite X] [Finite I]
    (𝓔 : Graded ℂ L X I → Prop) (p : PlanePrice literalAV)
    (n : ℕ) (d : Deg X I) (z : (Fin n → L) × Word n d) (δ B : ℝ) : Prop :=
  ∀ a, 𝓔 a → a.pressure p ≤ -δ → ‖a.sector n d z‖ ≤ B

/-- **No magnitude bridge on a scale-closed class.**  Under `literalAV`, if a class of encodings is
closed under nonzero coefficient scaling and contains one array with `pressure ≤ -δ` and nonzero
sector value, then no statement of the form "pressure `≤ -δ` implies encoded magnitude `≤ B`" can
hold on that class, for any `B`. -/
theorem not_magnitudeBridge_of_scale_closed {L X I : Type} [Finite L] [Finite X] [Finite I]
    (𝓔 : Graded ℂ L X I → Prop)
    (hclosed : ∀ a c, 𝓔 a → c ≠ 0 → 𝓔 (scaleCoeff a c))
    (p : PlanePrice literalAV) {n : ℕ} (hn : 0 < n) (d : Deg X I)
    (z : (Fin n → L) × Word n d) (δ B : ℝ) (a : Graded ℂ L X I) (ha : 𝓔 a)
    (hpress : a.pressure p ≤ -δ) (hsec : a.sector n d z ≠ 0) :
    ¬ MagnitudeBridge 𝓔 p n d z δ B := by
  intro hB
  obtain ⟨c, hc, hpress', hgt⟩ :=
    exists_scaleCoeff_sector_gt_of_pressure_le p a hn d z hsec hpress B
  exact not_lt_of_ge (hB (scaleCoeff a c) (hclosed a c ha hc) hpress') hgt

/-- The sharper form: **no function of the pressure alone, bounded on the contraction region, can
bound the encoded magnitude** on a scale-closed class. -/
theorem not_bounded_on_pressure_le {L X I : Type} [Finite L] [Finite X] [Finite I]
    (𝓔 : Graded ℂ L X I → Prop)
    (hclosed : ∀ a c, 𝓔 a → c ≠ 0 → 𝓔 (scaleCoeff a c))
    (p : PlanePrice literalAV) {n : ℕ} (hn : 0 < n) (d : Deg X I)
    (z : (Fin n → L) × Word n d) (δ : ℝ) (a : Graded ℂ L X I) (ha : 𝓔 a)
    (hpress : a.pressure p ≤ -δ) (hsec : a.sector n d z ≠ 0) :
    ¬ (∃ F : EReal → ℝ, (∀ b, 𝓔 b → b.pressure p ≤ -δ → ‖b.sector n d z‖ ≤ F (b.pressure p)) ∧
        ∃ B : ℝ, ∀ x : EReal, x ≤ -δ → F x ≤ B) := by
  rintro ⟨F, hF, B, hFB⟩
  obtain ⟨c, hc, hpres, hgt⟩ :=
    exists_scaleCoeff_sector_gt_of_pressure_le p a hn d z hsec hpress B
  have hle := hF (scaleCoeff a c) (hclosed a c ha hc) hpres
  have hFB' : F ((scaleCoeff a c).pressure p) ≤ B := hFB _ hpres
  linarith

/-- **The general principle.**  Let `H` be any property of arrays that is invariant under nonzero
coefficient scaling, and let `a` satisfy `H` with nonzero sector value at `(n, d, z)`.  Then no
bound `B` holds for `‖b.sector n d z‖` on all `b` satisfying `H`.  In particular the pressure
bounds of (C) can be replaced by any side hypotheses (score, placements, label view, degree
support) that are preserved by the scaling. -/
theorem not_bounded_of_scale_invariant {L X I : Type} [Finite L] [Finite X] [Finite I]
    (H : Graded ℂ L X I → Prop) (hinv : ∀ a c, H a → c ≠ 0 → H (scaleCoeff a c))
    (p : PlanePrice literalAV) {n : ℕ} (hn : 0 < n) (d : Deg X I)
    (z : (Fin n → L) × Word n d) (a : Graded ℂ L X I) (ha : H a) (hsec : a.sector n d z ≠ 0)
    (B : ℝ) :
    ¬ (∀ b, H b → ‖b.sector n d z‖ ≤ B) := by
  intro hB
  obtain ⟨c, hc, -, hgt⟩ := exists_scaleCoeff_sector_gt p a hn d z hsec B
  exact not_lt_of_ge (hB (scaleCoeff a c) (hinv a c ha hc)) hgt

/-- The (E)-interface instance of `MagnitudeBridge`: on every encoding of `φ(N)·T^×(U,N)` at the
correlation degree, the pressure bound `-δ` bounds the encoded magnitude by `ε·N`. -/
def CorrMagnitudeBridge (U N : ℕ) (p : PlanePrice literalAV) (δ ε : ℝ) : Prop :=
  MagnitudeBridge (CorrEncodes U N) p 1 corrDeg corrSectorOne δ (ε * (N : ℝ))

/-- **The no-go against the (E) interface.**  If the scale-closed class `CorrEncodes U N` contains
one contracting encoding and the correlation is nonzero, then no (M)-statement of the form
"pressure `≤ -δ` implies encoded magnitude `≤ ε·N`" can hold on it. -/
theorem not_corrMagnitudeBridge_of_contracting (U N : ℕ) (p : PlanePrice literalAV) (δ ε : ℝ)
    (a : Graded ℂ Unit Unit Unit) (ha : CorrEncodes U N a) (hpress : a.pressure p ≤ -δ)
    (hval : corrValue U N ≠ 0) :
    ¬ CorrMagnitudeBridge U N p δ ε :=
  not_magnitudeBridge_of_scale_closed (CorrEncodes U N)
    (fun b _ hb hc => corrEncodes_scaleCoeff U N b hb hc)
    p Nat.zero_lt_one corrDeg corrSectorOne δ (ε * (N : ℝ)) a ha hpress
    (ha.sector_ne_zero hval)

/-! ## Part 4: the class is not vacuous on the contraction side -/

/-- The negative score `-δ·(row degree + tap degree)` on `Deg Unit Unit`.  The score is an additive
map, so this is a legitimate score; it is the free choice that (C) would have to justify. -/
def negScore (δ : ℝ) : Deg Unit Unit →+ ℝ where
  toFun d := -δ * ((d.1 ()) + (d.2 ()))
  map_add' d e := by
    simp only [Prod.fst_add, Prod.snd_add, Finsupp.add_apply]
    push_cast
    ring
  map_zero' := by simp

/-- Replace the score of an array, keeping its label view, placements and coefficients. -/
def withScore {L X I : Type} (a : Graded ℂ L X I) (s : Deg X I →+ ℝ) : Graded ℂ L X I :=
  { a with score := s }

@[simp] lemma withScore_coeff {L X I : Type} (a : Graded ℂ L X I) (s : Deg X I →+ ℝ) :
    (withScore a s).coeff = a.coeff := rfl

@[simp] lemma withScore_sector {L X I : Type} (a : Graded ℂ L X I) (s : Deg X I →+ ℝ)
    (n : ℕ) (d : Deg X I) : (withScore a s).sector n d = a.sector n d := rfl

@[simp] lemma withScore_cost {L X I : Type} [Finite L] [Finite X] [Finite I]
    (a : Graded ℂ L X I) (s : Deg X I →+ ℝ) (p : PlanePrice literalAV) (n : ℕ) (d : Deg X I) :
    (withScore a s).cost p n d = a.cost p n d := rfl

/-- Changing only the score changes the pressure by the rate bound. -/
theorem pressure_withScore_le {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a : Graded ℂ L X I) (s : Deg X I →+ ℝ) {r : ℝ}
    (h : ∀ n, 0 < n → ∀ d, a.sector n d ≠ 0 → ((a.cost p n d).unbotD 0 + s d) / n ≤ r) :
    (withScore a s).pressure p ≤ (r : EReal) := by
  refine (withScore a s).pressure_le fun n hn d hsec => ?_
  exact EReal.coe_le_coe_iff.mpr (h n hn d hsec)

/-- The coefficients of the correlation array vanish away from the correlation degree. -/
lemma corrArray_coeff_eq_zero_of_ne (U N : ℕ) (l : Unit) (e : Deg Unit Unit) (he : e ≠ corrDeg) :
    (corrArray U N).coeff l e = 0 := by
  simp [corrArray, corrArrayOf, he]

/-- Every nonzero sector of the correlation array sits at the degree `n • corrDeg`. -/
lemma corrArray_sector_degree {U N n : ℕ} {d : Deg Unit Unit}
    {z : (Fin n → Unit) × Word n d} (hz : (corrArray U N).sector n d z ≠ 0) :
    d = n • corrDeg := by
  have hall : ∀ i : Fin n, z.2 i = corrDeg := by
    intro i
    by_contra hne
    exact hz (Finset.prod_eq_zero (Finset.mem_univ i)
      (corrArray_coeff_eq_zero_of_ne U N (z.1 i) (z.2 i) hne))
  rw [← z.2.sum_eq]
  simp [hall]

lemma corrDeg_apply : corrDeg.1 () = 1 ∧ corrDeg.2 () = 1 := by
  simp [corrDeg, baseDeg, dirDeg]

lemma negScore_nsmul_corrDeg (δ : ℝ) (n : ℕ) :
    negScore δ (n • corrDeg) = -δ * (2 * (n : ℝ)) := by
  simp only [negScore, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.smul_fst, Prod.smul_snd,
    Finsupp.smul_apply, nsmul_eq_mul, corrDeg_apply.1, corrDeg_apply.2]
  push_cast
  ring

/-- The MA23 correlation array with the negative score `-δ·(row degree + tap degree)`: the same
coefficients, hence the same encoded correlation, and a contracting pressure. -/
def corrArrayWithScore (U N : ℕ) (δ : ℝ) : Graded ℂ Unit Unit Unit :=
  withScore (corrArray U N) (negScore δ)

/-- Every nonzero sector of `corrArrayWithScore U N δ` has rate `-2δ`. -/
lemma corrArrayWithScore_rate (U N : ℕ) (p : PlanePrice literalAV) (δ : ℝ) {n : ℕ} (hn : 0 < n)
    {d : Deg Unit Unit} (hsec : (corrArray U N).sector n d ≠ 0) :
    (corrArrayWithScore U N δ).rate p n d = -2 * δ := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hsec
  have hcost : (corrArray U N).cost p n d = 0 :=
    cost_eq_zero_literalAV p (corrArray U N) rfl (fun _ => rfl) (fun _ => rfl) n d hsec
  change (((corrArray U N).cost p n d).unbotD 0 + negScore δ d) / (n : ℝ) = -2 * δ
  have h0 : ((0 : WithBot ℝ)).unbotD 0 = 0 := by simp
  rw [hcost, h0, zero_add, corrArray_sector_degree hz, negScore_nsmul_corrDeg]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- The pressure of `corrArrayWithScore U N δ` is at most `-δ`, for every `δ > 0` and every price
over `literalAV`. -/
theorem corrArrayWithScore_pressure_le (U N : ℕ) (p : PlanePrice literalAV) {δ : ℝ} (hδ : 0 < δ) :
    (corrArrayWithScore U N δ).pressure p ≤ -δ := by
  have hle : (corrArrayWithScore U N δ).pressure p ≤ ((-2 * δ : ℝ) : EReal) :=
    pressure_withScore_le p (corrArray U N) (negScore δ) fun n hn d hsec =>
      le_of_eq (corrArrayWithScore_rate U N p δ hn hsec)
  exact hle.trans (EReal.coe_le_coe_iff.mpr (by linarith))

/-- The one-copy sector of the correlation array at `corrDeg` is nonzero as soon as the correlation
is nonzero. -/
lemma corrArray_sector_one_ne_zero (U N : ℕ) [Fact (1 < N)] (hT : unitTypeIIAt U N ≠ 0) :
    (corrArray U N).sector 1 corrDeg ≠ 0 := by
  intro h0
  have h1 := congrFun h0 corrSectorOne
  rw [corrArray_sector U N corrSectorOne] at h1
  exact corrValue_ne_zero U N (Fact.out : 1 < N) hT h1

/-- The pressure of `corrArrayWithScore U N δ` is exactly `-2δ` when the correlation is nonzero. -/
theorem corrArrayWithScore_pressure_eq (U N : ℕ) [Fact (1 < N)] (p : PlanePrice literalAV)
    {δ : ℝ} (hT : unitTypeIIAt U N ≠ 0) :
    (corrArrayWithScore U N δ).pressure p = ((-2 * δ : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · exact pressure_withScore_le p (corrArray U N) (negScore δ) fun n hn d hsec =>
      le_of_eq (corrArrayWithScore_rate U N p δ hn hsec)
  · have hsec : (corrArray U N).sector 1 corrDeg ≠ 0 :=
      corrArray_sector_one_ne_zero U N hT
    have h := (corrArrayWithScore U N δ).rate_le_pressure p Nat.zero_lt_one (d := corrDeg) hsec
    rwa [corrArrayWithScore_rate U N p δ Nat.zero_lt_one hsec] at h

/-- `corrArrayWithScore U N δ` is an (E)-encoding: the score does not change the sector value. -/
theorem corrArrayWithScore_encodes (U N : ℕ) [Fact (1 < N)] (δ : ℝ) :
    CorrEncodes U N (corrArrayWithScore U N δ) :=
  corrArray_encodes U N

/-- **The contraction hypothesis of any (M)-statement is satisfiable on the (E) class**, for every
`(U, N)` with `N > 1`, every `δ > 0` and every price over `literalAV`: the score is a free choice
of the encoding. -/
theorem exists_corrEncodes_pressure_le (U N : ℕ) [Fact (1 < N)] (p : PlanePrice literalAV)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Graded ℂ Unit Unit Unit, CorrEncodes U N a ∧ a.pressure p ≤ -δ :=
  ⟨corrArrayWithScore U N δ, corrArrayWithScore_encodes U N δ,
    corrArrayWithScore_pressure_le U N p hδ⟩

/-- **The (E) interface admits no magnitude bridge under `literalAV`.**  For every price over
`literalAV`, every `δ > 0`, every `ε` and every `(U, N)` with `N > 1` and `T^×(U,N) ≠ 0`, no
statement of the form "on every encoding of `φ(N)·T^×(U,N)`, pressure `≤ -δ` implies encoded
magnitude `≤ ε·N`" holds.  The contraction premise is supplied by `corrArrayWithScore`. -/
theorem not_corrMagnitudeBridge (U N : ℕ) [Fact (1 < N)] (p : PlanePrice literalAV)
    {δ : ℝ} (hδ : 0 < δ) (hT : unitTypeIIAt U N ≠ 0) (ε : ℝ) :
    ¬ CorrMagnitudeBridge U N p δ ε :=
  not_corrMagnitudeBridge_of_contracting U N p δ ε (corrArrayWithScore U N δ)
    (corrArrayWithScore_encodes U N δ) (corrArrayWithScore_pressure_le U N p hδ)
    (corrValue_ne_zero U N (Fact.out : 1 < N) hT)

/-- The MA18 certificate `T^×(20) < -2` gives `T^×(cutU 20, 20) ≠ 0`. -/
theorem unitTypeIIAt_20_ne_zero : unitTypeIIAt (cutU 20) 20 ≠ 0 := by
  have h : unitTypeII 20 < -2 := MA18BridgeAudit.unitTypeII_20_lt
  unfold unitTypeII at h
  linarith

/-- **The route's magnitude bridge does not exist at `N = 20`.**  For every price over
`literalAV`, every `δ > 0` and every `ε`, no statement of the form "on every encoding of
`φ(20)·T^×(20)`, pressure `≤ -δ` implies encoded magnitude `≤ ε·20`" holds. -/
theorem not_corrMagnitudeBridge_20 (p : PlanePrice literalAV) {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) :
    ¬ CorrMagnitudeBridge (cutU 20) 20 p δ ε := by
  have : Fact (1 < 20) := ⟨by decide⟩
  exact not_corrMagnitudeBridge (cutU 20) 20 p hδ unitTypeIIAt_20_ne_zero ε

/-- **The uniform form of (M) is refuted.**  For every price over `literalAV`, every `δ > 0` and
every `ε`, there is no statement of the form "for every even `N` and every encoding `a` of
`φ(N)·T^×(N)`, pressure `≤ -δ` implies encoded magnitude `≤ ε·N`" — the instance `N = 20` already
contradicts it.  (A version of (M) asserted only for all sufficiently large even `N` is refuted by
the same argument at every `N > 1` with `T^×(N) ≠ 0`; that this happens for infinitely many even
`N` is not formalized here.) -/
theorem not_corrMagnitudeBridge_uniform (p : PlanePrice literalAV) {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) :
    ¬ (∀ N : ℕ, Even N → ∀ a : Graded ℂ Unit Unit Unit, CorrEncodes (cutU N) N a →
        a.pressure p ≤ -δ → ‖a.sector 1 corrDeg corrSectorOne‖ ≤ ε * (N : ℝ)) := by
  intro h
  exact not_corrMagnitudeBridge_20 p hδ ε (h 20 (by decide))

/-- A (M)-statement whose conclusion is the estimate itself has no content: since its hypothesis is
satisfiable for every `N` and every `δ > 0` by a free choice of score, it implies the estimate for
every `(U, N)` — and is therefore equivalent to it. -/
theorem corrMagnitudeBridge_imp_estimate (U N : ℕ) [Fact (1 < N)] (p : PlanePrice literalAV)
    {δ ε : ℝ} (hδ : 0 < δ)
    (h : ∀ a, CorrEncodes U N a → a.pressure p ≤ -δ → |unitTypeIIAt U N| ≤ ε * (N : ℝ)) :
    |unitTypeIIAt U N| ≤ ε * (N : ℝ) := by
  obtain ⟨a, ha, hpress⟩ := exists_corrEncodes_pressure_le U N p hδ
  exact h a ha hpress

/-! ## Part 5: the normalization that escapes the no-go -/

/-- The normalized (E) class: the sector value at the correlation degree is exactly
`φ(N)·T^×(U,N)` (`κ = 1`). -/
def CorrEncodesNormalized (U N : ℕ) (a : Graded ℂ Unit Unit Unit) : Prop :=
  a.sector 1 corrDeg corrSectorOne = corrValue U N

/-- The MA23 correlation array is normalized. -/
theorem corrArray_normalized (U N : ℕ) [Fact (1 < N)] :
    CorrEncodesNormalized U N (corrArray U N) :=
  corrArray_sector U N corrSectorOne

/-- **A normalized encoding cannot be scaled.**  If `a` and `scaleCoeff a c` are both normalized
and the correlation is nonzero, then `c = 1`.  The normalized class is therefore not scale-closed,
and the no-go of Part 3 does not apply to it. -/
theorem normalized_scaleCoeff_eq_one {U N : ℕ} {a : Graded ℂ Unit Unit Unit} {c : ℂ}
    (ha : CorrEncodesNormalized U N a) (hac : CorrEncodesNormalized U N (scaleCoeff a c))
    (hv : corrValue U N ≠ 0) : c = 1 := by
  have h1 : (scaleCoeff a c).sector 1 corrDeg corrSectorOne =
      c * a.sector 1 corrDeg corrSectorOne := by
    simpa using scaleCoeff_sector a c 1 corrDeg corrSectorOne
  rw [ha] at h1
  rw [hac] at h1
  exact mul_right_cancel₀ hv (h1.symm.trans (one_mul _).symm)

/-- Fixing a coefficient to `1` is exactly a normalization that forbids scaling: a nonempty class
all of whose members have coefficient `1` at `(l₀, d₀)` is not closed under nonzero coefficient
scaling. -/
theorem not_scale_closed_of_coeff_eq_one {L X I : Type} (𝓔 : Graded ℂ L X I → Prop)
    (l₀ : L) (d₀ : Deg X I) (hne : ∃ a, 𝓔 a) (h : ∀ a, 𝓔 a → a.coeff l₀ d₀ = 1) :
    ¬ (∀ a c, 𝓔 a → c ≠ 0 → 𝓔 (scaleCoeff a c)) := by
  intro hclosed
  obtain ⟨a, ha⟩ := hne
  have h1 : (scaleCoeff a (2 : ℂ)).coeff l₀ d₀ = 1 :=
    h (scaleCoeff a 2) (hclosed a 2 ha (by norm_num))
  change (2 : ℂ) * a.coeff l₀ d₀ = 1 at h1
  rw [h a ha] at h1
  norm_num at h1

/-! ## Part 6: the `n`-copy encoding -/

/-- **Scaling the legs of the `n`-copy encoding scales its coefficient by `c^n`** — the `n`-copy
analogue of `corrArrayOf_scaleCoeff` (`n = 2`).  The `n`-copy encoding therefore remains an
encoding after the legs are scaled. -/
theorem nCorrArrayOf_scaleCoeff {L : Type} [Fintype L] (n : ℕ) (a : Graded ℂ L Unit Unit)
    (f : (Fin n → L) → ℤ) (c : ℂ) (e : Deg Unit Unit) :
    (nCorrArrayOf n (scaleCoeff a c) f).coeff () e = c ^ n * (nCorrArrayOf n a f).coeff () e := by
  by_cases he : e = corrDeg
  · subst he
    simp only [nCorrArrayOf, scaleCoeff, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [splitPower_scale]
    ring
  · simp [nCorrArrayOf, he]

/-- **The `n`-copy encoding is scalable.**  Uniformly scaling it by `c ≠ 0` leaves its pressure
unchanged for every price over the Item 160 valuation, and multiplies its sector value by `c`. -/
theorem nCorrArray_scalable (U N n : ℕ) (p : PlanePrice literalAV) {c : ℂ} (hc : c ≠ 0) :
    (scaleCoeff (nCorrArray U N n) c).pressure p = (nCorrArray U N n).pressure p ∧
      (scaleCoeff (nCorrArray U N n) c).sector 1 corrDeg corrSectorOne =
        c * (nCorrArray U N n).sector 1 corrDeg corrSectorOne :=
  ⟨scaleCoeff_pressure p (nCorrArray U N n) hc,
    (scaleCoeff_sector (nCorrArray U N n) c 1 corrDeg corrSectorOne).trans (by rw [pow_one])⟩

end

end B1B1Port.MA24

#print axioms B1B1Port.MA24.scaleCoeff_pressure
#print axioms B1B1Port.MA24.scaleCoeff_pressure_le_iff
#print axioms B1B1Port.MA24.scaleCoeff_pressure_le_add_iff
#print axioms B1B1Port.MA24.exists_scaleCoeff_homogeneous_gt
#print axioms B1B1Port.MA24.exists_scaleCoeff_sector_gt
#print axioms B1B1Port.MA24.exists_scaleCoeff_sector_gt_of_pressure_le
#print axioms B1B1Port.MA24.sectorSum_scaleCoeff
#print axioms B1B1Port.MA24.sectorSum_literalCharArray_scaleCoeff
#print axioms B1B1Port.MA24.splitPower_scale
#print axioms B1B1Port.MA24.splitDot_scale
#print axioms B1B1Port.MA24.sign_normalized_bridge_scale
#print axioms B1B1Port.MA24.encodesAt_scaleCoeff
#print axioms B1B1Port.MA24.EncodesAt.sector_ne_zero
#print axioms B1B1Port.MA24.corrValue_ne_zero
#print axioms B1B1Port.MA24.corrValue_cutU
#print axioms B1B1Port.MA24.corrArray_encodes
#print axioms B1B1Port.MA24.nCorrArray_encodes
#print axioms B1B1Port.MA24.not_magnitudeBridge_of_scale_closed
#print axioms B1B1Port.MA24.not_bounded_on_pressure_le
#print axioms B1B1Port.MA24.not_bounded_of_scale_invariant
#print axioms B1B1Port.MA24.not_corrMagnitudeBridge_of_contracting
#print axioms B1B1Port.MA24.corrArrayWithScore_rate
#print axioms B1B1Port.MA24.corrArrayWithScore_pressure_le
#print axioms B1B1Port.MA24.corrArrayWithScore_pressure_eq
#print axioms B1B1Port.MA24.corrArrayWithScore_encodes
#print axioms B1B1Port.MA24.exists_corrEncodes_pressure_le
#print axioms B1B1Port.MA24.not_corrMagnitudeBridge
#print axioms B1B1Port.MA24.unitTypeIIAt_20_ne_zero
#print axioms B1B1Port.MA24.not_corrMagnitudeBridge_20
#print axioms B1B1Port.MA24.not_corrMagnitudeBridge_uniform
#print axioms B1B1Port.MA24.corrMagnitudeBridge_imp_estimate
#print axioms B1B1Port.MA24.corrArray_normalized
#print axioms B1B1Port.MA24.normalized_scaleCoeff_eq_one
#print axioms B1B1Port.MA24.not_scale_closed_of_coeff_eq_one
#print axioms B1B1Port.MA24.nCorrArrayOf_scaleCoeff
#print axioms B1B1Port.MA24.nCorrArray_scalable
