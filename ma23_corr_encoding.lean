import Mathlib
import ma10_bridge
import ma20_literal_encoding
import ma20_literal_valuation
import ma20_literal_rate
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Proof

/-!
# MA23 Item 164: the full signed correlation as a sector quantity

This file closes the encoding half (E) of `pressure-final-assembly` (Item 162), i.e. the node
`pressure-correlation-encoding` (Item 164) of `ATG.json`: Item 159 supplies only the bare
two-degree encoding of the *legs* `a(χ) = D_χ`, `a(1) = 1`, `b(χ) = conj P_χ`, `b(1) = 0`; it
encodes neither the sum over characters nor the `n`-copy split-power form.  Everything below is
built on the Item 159 array and the Item 160 valuation.

* **Part 0 — the trivial-valuation floor, in general.**  Under `literalAV` every nonzero sector of
  every array with trivial label view and origin placements costs `0` (`cost_eq_zero_literalAV`), so
  every nonzero sector of such a zero-score array has rate `0` (`rate_eq_zero_literalAV`) and its
  pressure is `0` exactly when the array is nonzero, `⊥` otherwise (`pressure_literalAV_eq`).
  Item 161's value `0` for the bare encoding is an instance of this, and so is the value for every
  encoding below: under the Item 160 valuation the sector calculus cannot produce a strict
  contraction on a zero-score array of this shape, whatever the encoding.

* **Part 1 — the `n`-copy split-power form as a signed sector sum.**
  `sectorSum a w d` is the `w`-weighted sum of the sector values of `a` at `n` copies and total
  degree `d`.  `sectorSum_twoDegArray` proves, for every two-degree array `A l` at `baseDeg`,
  `B l` at `dirDeg` and every integer weight `w` on label tuples, that
  `sectorSum (twoDegArray A B) w ((n − 1)·baseDeg + dirDeg) = splitDot w 1 A B`.
  Instantiated at the Item 159 array and the MA10 sign probe (`sectorSum_literalCharArray`), the
  sign-weighted sector sum at `n` copies is exactly `n(n−1)·φ(N)·T^×(N)`.

* **Part 2 — the correlation as a single sector value, through a discharged transform.**
  `corrArray U N` is a one-label array obtained from the two-copy product
  `(literalCharArray U N).prod (literalCharArray U N)` by an explicit `Transform`
  (`corrTransform`, the content of `Laws.kernel_copy`): the kernel contracts the two label legs
  along the diagonal `χ ↦ (χ, χ)` with the integral multiplier `χ(−1)` and contracts the degree
  legs to `baseDeg ⊕ dirDeg`.  Its one-copy sector at `corrDeg` **is** the correlation
  (`corrArray_sector`): `φ(N)·T^×(N)`, equivalently `φ(N)·(rawTypeII N − nonUnitTypeII N)`.
  `Transform.pressure` gives the pressure comparison
  `(corrArray U N).pressure p ≤ (literalCharArray U N).pressure p + (literalCharArray U N).pressure p`
  for every nonarchimedean absolute value `v` and every `p : PlanePrice v`
  (`pressure_corrArray_le`), and with the Item 160 valuation the pressure is exactly `0` exactly
  when the correlation is nonzero (`corrArray_pressure_eq_zero_iff`).

* **Part 3 — scalability (the Item 167 constraint).**  No coefficient is normalized: uniformly
  scaling the legs by `c` scales the encoded correlation by `c²` (`corrArrayOf_scaleCoeff`), and
  uniformly scaling the encoding by `c` leaves the pressure unchanged while multiplying the sector
  value by `c` (`corrArray_scalable`).  The encoding is therefore scalable, so the scale-invariance
  no-go recorded for Item 167 applies to it verbatim.

* **Part 4 — the `n`-copy split-power form as the output of a transform.**  For every `n`, the
  `n`-copy tensor power `nCopyArray n a` of the two-degree array is the source of an explicit
  `Transform` (`nCorrTransform`) whose output `nCorrArrayOf n a f` has at `corrDeg` the coefficient
  `splitDot f 1 A B`; for the Item 159 legs and the MA10 sign probe this is
  `n(n−1)·φ(N)·T^×(N)` (`nCorrArray_sector`), and under the Item 160 valuation the pressure is
  again exactly `0` (`nCorrArray_pressure_eq_zero`).

What is **not** claimed: no strictly contracting comparison (Item 165), no magnitude bridge
(Item 166), no Type-II estimate.  As in Items 160–161 the statements that quantify over
`p : PlanePrice v` are conditional on the existence of such a price; none is constructed here.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
open B1B1Port.ATGTypeII B1B1Port.MA10 B1B1Port.MA20 B1B1Port.MA4

namespace B1B1Port.MA23

noncomputable section
open scoped Classical

/-- Words of a fixed total degree are finite, so they can be summed over. -/
noncomputable instance (priority := low) {X I : Type*} {n : ℕ} {d : Deg X I} :
    Fintype (Word n d) :=
  Fintype.ofFinite _

/-! ## Part 0: under the Item 160 valuation every zero-score array has pressure `0` -/

/-- For an array with trivial label view and origin placements, the sector view is the atom view at
the origin: away from the origin it carries no information, and at the origin the label center and
the origin placements separate. -/
lemma sectorView_le_atom {L X I : Type} [Finite X] [Finite I] (a : Graded ℂ L X I)
    (hl : a.label = ⊥) (hr : ∀ x, a.row x = 0) (ht : ∀ i, a.tap i = 0) (n : ℕ) (d : Deg X I) :
    a.sectorView n d ≤ View.atom 0 ((Fin n → L) × Word n d) := by
  intro s x y h
  by_cases hs : s = 0
  · subst hs
    have hxy : x = y := h rfl
    subst hxy
    exact ⟨(a.label.center.pow n).refl 0 x.1, ((a.degreeView.pow n).comap Word.val).refl 0 x.2⟩
  · refine ⟨?_, ?_⟩
    · change ∀ i, a.label.center.rel s (x.1 i) (y.1 i)
      intro i
      simp [hl, hs]
    · change ∀ i, a.degreeView.rel s (x.2 i) (y.2 i)
      intro i
      rw [Graded.degreeView_rel]
      exact ⟨fun x' hx' => absurd (hx'.trans (hr x')) hs,
        fun i' hi' => absurd (hi'.trans (ht i')) hs⟩

/-- **Under the trivial absolute value every nonzero sector of an array with trivial label view and
origin placements costs `0`.**  `Price.entry_le_cost` bounds the cost below by
`logBot (v (entry)) = 0`, and the atom view at the origin bounds it above by the same number. -/
theorem cost_eq_zero_literalAV {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a : Graded ℂ L X I) (hl : a.label = ⊥)
    (hr : ∀ x, a.row x = 0) (ht : ∀ i, a.tap i = 0) (n : ℕ) (d : Deg X I)
    (hsec : a.sector n d ≠ 0) : a.cost p n d = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, a.sector n d z ≠ 0 := Function.ne_iff.mp hsec
  have hge : ((0 : ℝ) : WithBot ℝ) ≤ a.cost p n d := by
    have h := p.entry_le_cost (a.sectorView_separates n d) (a.sector n d) z
    rwa [literalAV_eq_one_of_ne_zero hz, logBot_one] at h
  have hle : a.cost p n d ≤ 0 := by
    have h := p.cost_mono (sectorView_le_atom a hl hr ht n d) (a.sector n d)
    rw [p.cost_atom 0 (a.sector n d) z
        (fun y => (literalAV_le_one _).trans (le_of_eq (literalAV_eq_one_of_ne_zero hz).symm)),
      literalAV_eq_one_of_ne_zero hz, logBot_one] at h
    exact h
  exact le_antisymm hle hge

/-- With zero score, every nonzero sector has rate `0` under the trivial absolute value. -/
theorem rate_eq_zero_literalAV {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a : Graded ℂ L X I) (hl : a.label = ⊥)
    (hr : ∀ x, a.row x = 0) (ht : ∀ i, a.tap i = 0) (hs : a.score = 0) (n : ℕ)
    (d : Deg X I) (hsec : a.sector n d ≠ 0) : a.rate p n d = 0 := by
  unfold Graded.rate
  rw [cost_eq_zero_literalAV p a hl hr ht n d hsec]
  simp [hs]

/-- With zero score and one nonzero sector, the pressure is exactly `0` under the trivial absolute
value. -/
theorem pressure_eq_zero_literalAV {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a : Graded ℂ L X I) (hl : a.label = ⊥)
    (hr : ∀ x, a.row x = 0) (ht : ∀ i, a.tap i = 0) (hs : a.score = 0) {n : ℕ} (hn : 0 < n)
    {d : Deg X I} (hsec : a.sector n d ≠ 0) : a.pressure p = 0 := by
  refine le_antisymm ?_ ?_
  · refine a.pressure_le fun m _ e he => ?_
    rw [rate_eq_zero_literalAV p a hl hr ht hs m e he]
    simp
  · have h := a.rate_le_pressure p hn hsec
    rw [rate_eq_zero_literalAV p a hl hr ht hs n d hsec] at h
    simpa using h

/-- **The trivial-valuation floor, in general.**  For every zero-score array and every price over
`literalAV`, the pressure is `0` exactly when the array is nonzero (and `⊥` otherwise, by
`Graded.pressure_eq_bot`). -/
theorem pressure_literalAV_eq {L X I : Type} [Finite L] [Finite X] [Finite I]
    (p : PlanePrice literalAV) (a : Graded ℂ L X I) (hl : a.label = ⊥)
    (hr : ∀ x, a.row x = 0) (ht : ∀ i, a.tap i = 0) (hs : a.score = 0) :
    a.pressure p = 0 ↔ a.coeff ≠ 0 := by
  constructor
  · intro h0 hcoeff
    have hbot : a.pressure p = ⊥ := (a.pressure_eq_bot p).mpr hcoeff
    rw [h0] at hbot
    exact EReal.zero_ne_bot hbot
  · intro hcoeff
    obtain ⟨l, hl'⟩ : ∃ l, a.coeff l ≠ 0 := Function.ne_iff.mp hcoeff
    obtain ⟨d, hld⟩ : ∃ d, a.coeff l d ≠ 0 := Function.ne_iff.mp hl'
    have hsec : a.sector 1 d ≠ 0 := by
      intro h0
      have h1 := congrFun h0 (fun _ : Fin 1 => l, (⟨fun _ => d, by simp⟩ : Word 1 d))
      simp [Graded.sector_apply] at h1
      exact hld h1
    exact pressure_eq_zero_literalAV p a hl hr ht hs Nat.zero_lt_one hsec

/-! ## Part 1: the `n`-copy split-power form as a signed sector sum -/

/-- A two-degree array: `A l` at `baseDeg`, `B l` at `dirDeg`, `0` at every other degree, with
trivial label view, origin placements and zero score.  The Item 159 array is the instance
`A = bridgeA U N`, `B = bridgeB N`. -/
def twoDegArray {L : Type} (A B : L → ℂ) : Graded ℂ L Unit Unit where
  label := ⊥
  row := fun _ => (0 : Plane)
  tap := fun _ => (0 : Plane)
  score := 0
  coeff l d := if d = baseDeg then A l else if d = dirDeg then B l else 0

lemma literalCharArray_eq_twoDegArray (U N : ℕ) :
    literalCharArray U N = twoDegArray (bridgeA U N) (bridgeB N) := rfl

/-- The total degree of the `n`-copy sector carrying the first split power: `n − 1` base copies
and one direction copy. -/
def splitDeg (n : ℕ) : Deg Unit Unit := (n - 1) • baseDeg + dirDeg

lemma splitDeg_tap (n : ℕ) : (splitDeg n).2 () = 1 := by
  simp [splitDeg, baseDeg, dirDeg]

/-- The degree word with `dirDeg` at position `k` and `baseDeg` everywhere else. -/
def dirWord {n : ℕ} (k : Fin n) : Word n (splitDeg n) where
  val j := if j = k then dirDeg else baseDeg
  sum_eq := by
    have h : (∑ j : Fin n, (if j = k then dirDeg else baseDeg)) =
        dirDeg + ∑ j ∈ Finset.univ.erase k, baseDeg := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      exact ite_eq_right (Finset.mem_erase.mp hj).1
    rw [h]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin]
    exact add_comm _ _

/-- A word of total degree `splitDeg n` whose entries are all `baseDeg` or `dirDeg` has `dirDeg`
at exactly one position, and `baseDeg` at every other position. -/
lemma exists_dirDeg_of_good {n : ℕ} (w : Word n (splitDeg n))
    (hw : ∀ k, w k = baseDeg ∨ w k = dirDeg) :
    ∃ k : Fin n, w k = dirDeg ∧ ∀ j, j ≠ k → w j = baseDeg := by
  have hsum : ∑ k : Fin n, (w k).2 () = 1 := by
    have h1 : (∑ k : Fin n, w k).2 () = (splitDeg n).2 () :=
      congrArg (fun e : Deg Unit Unit => e.2 ()) w.sum_eq
    rw [Prod.snd_sum, Finsupp.finsetSum_apply] at h1
    rw [h1, splitDeg_tap]
  have hite : ∀ k : Fin n, (w k).2 () = if w k = dirDeg then 1 else 0 := by
    intro k
    rcases hw k with hk | hk
    · rw [hk, ite_eq_right baseDeg_ne_dirDeg]
      simp [baseDeg]
    · rw [hk, ite_eq_left rfl]
      simp [dirDeg]
  have hcard : (Finset.univ.filter (fun k : Fin n => w k = dirDeg)).card = 1 := by
    calc (Finset.univ.filter (fun k : Fin n => w k = dirDeg)).card
        = ∑ k ∈ (Finset.univ : Finset (Fin n)), if w k = dirDeg then (1 : ℕ) else 0 :=
          (Finset.sum_boole (fun k : Fin n => w k = dirDeg) Finset.univ).symm
      _ = ∑ k : Fin n, (w k).2 () := Finset.sum_congr rfl fun k _ => (hite k).symm
      _ = 1 := hsum
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
  refine ⟨k, ?_, ?_⟩
  · have hmem : k ∈ Finset.univ.filter (fun j : Fin n => w j = dirDeg) := by
      rw [hk]
      exact Finset.mem_singleton_self k
    exact (Finset.mem_filter.mp hmem).2
  · intro j hjk
    rcases hw j with hj | hj
    · exact hj
    · exfalso
      have hmem : j ∈ Finset.univ.filter (fun i : Fin n => w i = dirDeg) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hk, Finset.mem_singleton] at hmem
      exact hjk hmem

/-- **The split power is a sum of sector values.**  For a two-degree coefficient function
`c l d = A l` at `baseDeg`, `B l` at `dirDeg`, `0` elsewhere, the sum over all degree words of total
degree `(n − 1)·baseDeg + dirDeg` of the copywise products `∏ k, c (i k) (w k)` is the first split
power `splitPower n 1 A B i`. -/
lemma word_sum_twoDeg {L : Type} (A B : L → ℂ) (n : ℕ) (i : Fin n → L) :
    (∑ w : Word n (splitDeg n),
      ∏ k : Fin n, (if w k = baseDeg then A (i k) else if w k = dirDeg then B (i k) else 0))
    = splitPower n 1 A B i := by
  let c : L → Deg Unit Unit → ℂ := fun l d => if d = baseDeg then A l else if d = dirDeg then B l else 0
  let good : Finset (Word n (splitDeg n)) :=
    Finset.univ.filter (fun w => ∀ k, w k = baseDeg ∨ w k = dirDeg)
  have hsub : (∑ w : Word n (splitDeg n), ∏ k, c (i k) (w k)) = ∑ w ∈ good, ∏ k, c (i k) (w k) := by
    refine (Finset.sum_subset (Finset.subset_univ good) ?_).symm
    intro w _ hw
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_or] at hw
    obtain ⟨k, hk1, hk2⟩ := hw
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [c, hk1, hk2])
  change (∑ w : Word n (splitDeg n), ∏ k, c (i k) (w k)) = _
  rw [hsub]
  symm
  rw [splitPower_sum, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, Finset.sdiff_singleton_eq_erase]
  refine Finset.sum_bij (fun k _ => dirWord k) ?_ ?_ ?_ ?_
  · intro k _
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    by_cases hjk : j = k
    · simp [dirWord, hjk]
    · simp [dirWord, hjk]
  · intro k₁ _ k₂ _ h
    by_contra hne
    have h1 : dirWord k₁ k₁ = dirDeg := by simp [dirWord]
    have h2 : dirWord k₂ k₁ = baseDeg := by simp [dirWord, hne]
    have h3 : (dirWord k₁).val k₁ = (dirWord k₂).val k₁ := congrArg (fun w => w.val k₁) h
    rw [h1, h2] at h3
    exact baseDeg_ne_dirDeg h3.symm
  · intro w hw
    obtain ⟨k, hk1, hk2⟩ := exists_dirDeg_of_good w (Finset.mem_filter.mp hw).2
    refine ⟨k, Finset.mem_univ k, Word.ext fun j => ?_⟩
    by_cases hjk : j = k
    · subst hjk
      simp [dirWord, hk1]
    · simp [dirWord, hjk, hk2 j hjk]
  · intro k _
    have hprod : (∏ j : Fin n, c (i j) (dirWord k j)) =
        ∏ j : Fin n, (if j = k then B (i j) else A (i j)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hjk : j = k
      · subst hjk
        simp [dirWord, c, dirDeg_ne_baseDeg]
      · simp [dirWord, hjk, c]
    rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have hrest : (∏ j ∈ Finset.univ.erase k, (if j = k then B (i j) else A (i j))) =
        ∏ j ∈ Finset.univ.erase k, A (i j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1]
    rw [hrest]

/-- The `w`-weighted sum of the sector values of `a` at `n` copies and total degree `d`. -/
def sectorSum {L X I : Type} [Fintype L] {n : ℕ} (a : Graded ℂ L X I)
    (w : (Fin n → L) → ℤ) (d : Deg X I) : ℂ :=
  ∑ z : (Fin n → L) × Word n d, (w z.1 : ℂ) * a.sector n d z

/-- **The split-power pairing is a sector sum.**  For every two-degree array and every integer
weight on label tuples, the weighted sum of the sector values at `n` copies and total degree
`(n − 1)·baseDeg + dirDeg` is `splitDot w 1 A B`. -/
theorem sectorSum_twoDegArray {L : Type} [Fintype L] (A B : L → ℂ) (n : ℕ)
    (w : (Fin n → L) → ℤ) :
    sectorSum (twoDegArray A B) w (splitDeg n) = splitDot w 1 A B := by
  unfold sectorSum splitDot
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  exact word_sum_twoDeg A B n i

/-- **The `n`-copy correlation as a signed sector sum.**  For the Item 159 array and the MA10
sign probe, the weighted sum of the `n`-copy sector values at degree `(n − 1)·baseDeg + dirDeg`
is exactly `n(n − 1)·φ(N)·T^×(N)`. -/
theorem sectorSum_literalCharArray (U N n : ℕ) [Fact (1 < N)] :
    sectorSum (literalCharArray U N) (signProbe (charSign N) n) (splitDeg n) =
      (n * (n - 1) : ℂ) * (N.totient : ℂ) * (unitTypeIIAt U N : ℂ) := by
  rw [literalCharArray_eq_twoDegArray, sectorSum_twoDegArray]
  exact sign_normalized_bridge U N n

/-- Every nonzero `n`-copy sector of the Item 159 array at the correlation degree has rate `0`,
for every price over the Item 160 valuation (Item 161 applied at `splitDeg n`). -/
theorem literalCharArray_rate_splitDeg (U N n : ℕ) (p : PlanePrice literalAV) (hn : 0 < n)
    (h : (literalCharArray U N).sector n (splitDeg n) ≠ 0) :
    (literalCharArray U N).rate p n (splitDeg n) = 0 :=
  literalCharArray_rate_eq_zero U N p hn h

/-! ## Part 2: the correlation as a single sector value, through a discharged transform -/

/-- The degree at which the correlation array carries its single coefficient: one base copy and
one direction copy. -/
def corrDeg : Deg Unit Unit := baseDeg + dirDeg

/-- The signed diagonal contraction of a character-labelled two-degree array: one label, and at
`corrDeg` the coefficient `Σ_χ χ(−1)·a(χ, baseDeg)·a(χ, dirDeg)`. -/
def corrArrayOf (N : ℕ) (a : Graded ℂ (CharAtomIdx N) Unit Unit) : Graded ℂ Unit Unit Unit where
  label := ⊥
  row := fun _ => (0 : Plane)
  tap := fun _ => (0 : Plane)
  score := 0
  coeff _ e :=
    if e = corrDeg then
      ∑ χ : DirichletCharacter ℂ N,
        (charSign N χ : ℂ) * a.coeff (some χ) baseDeg * a.coeff (some χ) dirDeg
    else 0

/-- The correlation array of the Item 159 legs. -/
def corrArray (U N : ℕ) : Graded ℂ Unit Unit Unit := corrArrayOf N (literalCharArray U N)

/-- The coefficient of the correlation array at `corrDeg` is the signed character correlation,
which is `φ(N)·T^×(N)` by the MA10 bridge. -/
theorem corrArray_coeff (U N : ℕ) [Fact (1 < N)] :
    (corrArray U N).coeff () corrDeg = (N.totient : ℂ) * (unitTypeIIAt U N : ℂ) := by
  simp only [corrArray, corrArrayOf, ↓reduceIte, literalCharArray_base, literalCharArray_dir,
    bridgeA, bridgeB, charSign_cast]
  rw [sum_chars_bridge]

/-- **The correlation is a sector value.**  The one-copy sector of the correlation array at
`corrDeg` is exactly `φ(N)·T^×(N)`. -/
theorem corrArray_sector (U N : ℕ) [Fact (1 < N)] (z : (Fin 1 → Unit) × Word 1 corrDeg) :
    (corrArray U N).sector 1 corrDeg z = (N.totient : ℂ) * (unitTypeIIAt U N : ℂ) := by
  have hz : z.2 default = corrDeg := by
    have h := z.2.sum_eq
    rwa [Fintype.sum_unique] at h
  have hl : z.1 default = () := Subsingleton.elim _ _
  rw [Graded.sector_apply, Fintype.prod_unique, hz, hl]
  exact corrArray_coeff U N

/-- The same sector value, with `T^×(N) = rawTypeII N − nonUnitTypeII N` made explicit. -/
theorem corrArray_sector_rawTypeII (N : ℕ) [Fact (1 < N)] (z : (Fin 1 → Unit) × Word 1 corrDeg) :
    (corrArray (cutU N) N).sector 1 corrDeg z =
      (N.totient : ℂ) * ((rawTypeII N - nonUnitTypeII N : ℝ) : ℂ) := by
  rw [corrArray_sector (cutU N) N z]
  have h : unitTypeIIAt (cutU N) N = rawTypeII N - nonUnitTypeII N := by
    have hsum : rawTypeII N = unitTypeIIAt (cutU N) N + nonUnitTypeII N :=
      rawTypeII_eq_unit_add_nonUnit N
    linarith
  rw [h]

/-- The sign of a label: `χ(−1)` on a character, `0` on the unit index. -/
def charSignOf (N : ℕ) : CharAtomIdx N → ℤ
  | some χ => charSign N χ
  | none => 0

/-- The source degree of the two-copy product that carries one base copy and one direction copy. -/
def pairDeg : Deg (Unit ⊕ Unit) (Unit ⊕ Unit) := Graded.split.symm (baseDeg, dirDeg)

/-- The diagonal contraction kernel: at the output degree `corrDeg` and the source degree
`pairDeg` it pairs the two label legs when they are equal, with the integral multiplier
`χ(−1)`; it is `0` everywhere else. -/
def corrKernel (N : ℕ) (l : CharAtomIdx N × CharAtomIdx N)
    (d : Deg (Unit ⊕ Unit) (Unit ⊕ Unit)) (e : Deg Unit Unit) (_ : Unit) : ℤ :=
  if e = corrDeg then
    if d = pairDeg then
      if l.1 = l.2 then charSignOf N l.1 else 0
    else 0
  else 0

/-- With origin placements, the degree view at the origin separates. -/
lemma degreeView_rel_zero {L X I : Type} [Finite X] [Finite I] (a : Graded ℂ L X I)
    (hr : ∀ x, a.row x = 0) (ht : ∀ i, a.tap i = 0) {d e : Deg X I}
    (h : a.degreeView.rel 0 d e) : d = e := by
  rw [Graded.degreeView_rel] at h
  exact Prod.ext (Finsupp.ext fun x => h.1 x (hr x).symm) (Finsupp.ext fun i => h.2 i (ht i).symm)

/-- **The kernel identity.**  The coefficient of the correlation array is the diagonal
contraction of the two-copy product array by `corrKernel`. -/
lemma corrArrayOf_coeff_eq_kernel (N : ℕ) (a : Graded ℂ (CharAtomIdx N) Unit Unit)
    (e : Deg Unit Unit) :
    (corrArrayOf N a).coeff () e =
      ∑ᶠ l : {l : CharAtomIdx N × CharAtomIdx N // (fun _ => ()) l = ()},
        ∑ᶠ d : Deg (Unit ⊕ Unit) (Unit ⊕ Unit),
          (a.prod a).coeff l.1 d * Int.castRingHom ℂ (corrKernel N l.1 d e ()) := by
  have houter :
      (∑ᶠ l : {l : CharAtomIdx N × CharAtomIdx N // (fun _ => ()) l = ()},
        ∑ᶠ d, (a.prod a).coeff l.1 d * Int.castRingHom ℂ (corrKernel N l.1 d e ())) =
      ∑ l : CharAtomIdx N × CharAtomIdx N,
        ∑ᶠ d, (a.prod a).coeff l d * Int.castRingHom ℂ (corrKernel N l d e ()) := by
    rw [finsum_eq_sum_of_fintype]
    let ev : {l : CharAtomIdx N × CharAtomIdx N // (fun _ => ()) l = ()} ≃
        CharAtomIdx N × CharAtomIdx N :=
      { toFun := fun l => l.1
        invFun := fun l => ⟨l, rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv ev _ _ (fun _ => rfl)
  rw [houter]
  by_cases he : e = corrDeg
  · rw [he]
    simp only [corrArrayOf, ↓reduceIte]
    have hinner : ∀ l : CharAtomIdx N × CharAtomIdx N,
        (∑ᶠ d, (a.prod a).coeff l d * Int.castRingHom ℂ (corrKernel N l d corrDeg ())) =
          (a.prod a).coeff l pairDeg * ((if l.1 = l.2 then charSignOf N l.1 else 0 : ℤ) : ℂ) := by
      intro l
      rw [finsum_eq_single _ pairDeg]
      · simp [corrKernel]
      · intro d hd
        simp [corrKernel, hd]
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
    have hdiag : ∀ l₁ : CharAtomIdx N,
        (∑ l₂ : CharAtomIdx N, (a.prod a).coeff (l₁, l₂) pairDeg *
          ((if l₁ = l₂ then charSignOf N l₁ else 0 : ℤ) : ℂ)) =
        a.coeff l₁ baseDeg * a.coeff l₁ dirDeg * (charSignOf N l₁ : ℂ) := by
      intro l₁
      rw [Finset.sum_eq_single l₁]
      · have hp : (a.prod a).coeff (l₁, l₁) pairDeg = a.coeff l₁ baseDeg * a.coeff l₁ dirDeg := by
          simp [Graded.prod, pairDeg]
        rw [hp]
        simp
      · intro l₂ _ hne
        have hne' : l₁ ≠ l₂ := fun h => hne h.symm
        simp [hne']
      · intro h
        exact absurd (Finset.mem_univ l₁) h
    simp_rw [hdiag]
    rw [Fintype.sum_option]
    simp only [charSignOf, Int.cast_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  · simp only [corrArrayOf, he, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun l _ => ?_
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    simp [corrKernel, he]

/-- **The correlation transform.**  The correlation array is the output of a `Transform` (the
content of `Laws.kernel_copy`) whose source is the two-copy product of a character-labelled
two-degree array with origin placements and zero score: the label legs are contracted to the
single label `()`, the copy leg is trivial, the kernel is `corrKernel`, the multiplier ring is
`ℤ`, and the budget is `η = 0`. -/
def corrTransform (N : ℕ) (a : Graded ℂ (CharAtomIdx N) Unit Unit)
    (hr : ∀ x, a.row x = 0) (ht : ∀ i, a.tap i = 0) (hs : a.score = 0)
    (v : AbsoluteValue ℂ ℝ) (hv : IsNonarchimedean v) :
    Transform v (a.prod a) (corrArrayOf N a) 0 ℤ Unit where
  φ := Int.castRingHom ℂ
  hv := fun x => hv.apply_intCast_le_one (by simp) (by simp) (fun b => v.map_neg b)
  f := fun _ => ()
  B := ⊥
  hf := by
    have h : (⊥ : View Plane Unit).comap (fun _ : CharAtomIdx N × CharAtomIdx N => ()) = ⊥ := by
      ext s x y
      simp
    rw [h]
    exact bot_le
  s := 0
  g := id
  hl := by
    intro s x y h
    exact h
  U := corrKernel N
  hp := by
    refine ⟨{0}, 1, fun i z => if i = 0 then corrKernel N z.1 z.2.1 z.2.2.1 z.2.2.2 else 1, ?_, ?_⟩
    · intro i
      by_cases hi : i = 0
      · subst hi
        intro x y h
        have h1 : x.1 = y.1 := h.1.2 rfl
        have h2 : x.2.1 = y.2.1 :=
          degreeView_rel_zero (a.prod a)
            (fun s => by cases s <;> simp [Graded.prod, hr])
            (fun s => by cases s <;> simp [Graded.prod, ht]) h.2.1
        have h3 : x.2.2.1 = y.2.2.1 :=
          degreeView_rel_zero (corrArrayOf N a) (fun _ => rfl) (fun _ => rfl) h.2.2.1
        have h4 : x.2.2.2 = y.2.2.2 := (View.rel_atom 0 0 x.2.2.2 y.2.2.2).mp h.2.2.2 rfl
        simp [h1, h2, h3, h4]
      · intro x y _
        simp [hi]
    · intro z
      simp
  hfin := fun l e j => (Set.finite_singleton pairDeg).subset fun d hd => by
    by_contra hne
    have hne' : d ≠ pairDeg := by simpa using hne
    exact hd (by simp [corrKernel, hne'])
  hcoeff := by
    intro l' e j
    cases l'
    cases j
    simp only [id_eq, ↓reduceIte]
    exact corrArrayOf_coeff_eq_kernel N a e
  hscore := by
    intro l d e j _
    simp [Graded.prod, corrArrayOf, hs]

/-- `Transform.pressure` for the correlation transform: for every nonarchimedean absolute value
`v` and every `p : PlanePrice v`, the pressure of the correlation array is at most the pressure of
the two-copy product of the source. -/
theorem pressure_corrArrayOf_le (N : ℕ) (a : Graded ℂ (CharAtomIdx N) Unit Unit)
    (hr : ∀ x, a.row x = 0) (ht : ∀ i, a.tap i = 0) (hs : a.score = 0)
    (v : AbsoluteValue ℂ ℝ) (hv : IsNonarchimedean v) (p : PlanePrice v) :
    (corrArrayOf N a).pressure p ≤ (a.prod a).pressure p + 0 :=
  (corrTransform N a hr ht hs v hv).pressure p

/-- **The pressure comparison for the correlation encoding.**  For every nonarchimedean absolute
value `v` and every `p : PlanePrice v`,
`(corrArray U N).pressure p ≤ (literalCharArray U N).pressure p + (literalCharArray U N).pressure p`. -/
theorem pressure_corrArray_le (U N : ℕ) (v : AbsoluteValue ℂ ℝ) (hv : IsNonarchimedean v)
    (p : PlanePrice v) :
    (corrArray U N).pressure p ≤
      (literalCharArray U N).pressure p + (literalCharArray U N).pressure p := by
  have h := pressure_corrArrayOf_le N (literalCharArray U N) (fun _ => rfl) (fun _ => rfl) rfl v hv p
  rw [(Graded.law.press p).prod (literalCharArray U N) (literalCharArray U N)] at h
  simpa [corrArray] using h

/-- With the Item 160 valuation the pressure of the correlation array is at most `0`: the
transform pays nothing and the Item 161 array has pressure `0`. -/
theorem corrArray_pressure_le_zero (U N : ℕ) (p : PlanePrice literalAV) :
    (corrArray U N).pressure p ≤ 0 := by
  have h := pressure_corrArray_le U N literalAV literalAV_isNonarchimedean p
  rw [literalCharArray_pressure_eq_zero U N p] at h
  simpa using h

/-- The unique one-copy sector of the correlation array at `corrDeg`. -/
def corrSectorOne : (Fin 1 → Unit) × Word 1 corrDeg :=
  (fun _ => (), ⟨fun _ => corrDeg, by simp⟩)

/-- **The pressure of the correlation encoding is exactly `0`** whenever the correlation is
nonzero, for every price over the Item 160 valuation. -/
theorem corrArray_pressure_eq_zero (U N : ℕ) [Fact (1 < N)] (p : PlanePrice literalAV)
    (h : unitTypeIIAt U N ≠ 0) : (corrArray U N).pressure p = 0 := by
  refine pressure_eq_zero_literalAV p (corrArray U N) rfl (fun _ => rfl) (fun _ => rfl) rfl
    Nat.zero_lt_one (d := corrDeg) ?_
  intro h0
  have h1 := congrFun h0 corrSectorOne
  rw [corrArray_sector U N corrSectorOne] at h1
  have hN : 0 < N := by
    have h1' : 1 < N := Fact.out
    omega
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hN).ne')
    (Complex.ofReal_ne_zero.mpr h) h1

/-- The pressure of the correlation encoding is `0` exactly when the correlation is nonzero; when
the correlation vanishes the encoding is the zero array and its pressure is `⊥`. -/
theorem corrArray_pressure_eq_zero_iff (U N : ℕ) [Fact (1 < N)] (p : PlanePrice literalAV) :
    (corrArray U N).pressure p = 0 ↔ unitTypeIIAt U N ≠ 0 := by
  constructor
  · intro h0 hT
    have hbot : (corrArray U N).pressure p = ⊥ := by
      rw [Graded.pressure_eq_bot]
      funext l e
      cases l
      by_cases he : e = corrDeg
      · subst he
        change (corrArray U N).coeff () corrDeg = 0
        rw [corrArray_coeff U N, hT]
        simp
      · change (corrArrayOf N (literalCharArray U N)).coeff () e = 0
        simp [corrArrayOf, he]
    rw [h0] at hbot
    exact EReal.zero_ne_bot hbot
  · exact corrArray_pressure_eq_zero U N p

/-! ## Part 3: scalability (the Item 167 constraint) -/

/-- The construction is linear in the legs: uniformly scaling the coefficients of the source
array by `c` scales every coefficient of the correlation array by `c²`.  No coefficient is
normalized, so the encoding remains an encoding after scaling. -/
theorem corrArrayOf_scaleCoeff (N : ℕ) (a : Graded ℂ (CharAtomIdx N) Unit Unit) (c : ℂ)
    (e : Deg Unit Unit) :
    (corrArrayOf N (scaleCoeff a c)).coeff () e = c ^ 2 * (corrArrayOf N a).coeff () e := by
  by_cases he : e = corrDeg
  · subst he
    simp only [corrArrayOf, scaleCoeff, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  · simp [corrArrayOf, he]

/-- **The encoding is scalable.**  Uniformly scaling the correlation array by `c ≠ 0` leaves its
pressure unchanged for every price over the Item 160 valuation, and multiplies its sector value
by `c`.  This is exactly the hypothesis under which the scale-invariance no-go recorded for
Item 167 applies. -/
theorem corrArray_scalable (U N : ℕ) (p : PlanePrice literalAV) {c : ℂ} (hc : c ≠ 0) :
    (scaleCoeff (corrArray U N) c).pressure p = (corrArray U N).pressure p ∧
      (scaleCoeff (corrArray U N) c).sector 1 corrDeg corrSectorOne =
        c * (corrArray U N).sector 1 corrDeg corrSectorOne :=
  ⟨pressure_scaleCoeff_literalAV p (corrArray U N) hc,
    (scaleCoeff_sector (corrArray U N) c 1 corrDeg corrSectorOne).trans (by rw [pow_one])⟩

/-! ## Part 4: the `n`-copy split-power form as the output of a transform -/

lemma degUnitUnit_eq (e : Deg Unit Unit) :
    (Finsupp.single () (e.1 ()), Finsupp.single () (e.2 ())) = e := by
  refine Prod.ext (Finsupp.ext fun u => ?_) (Finsupp.ext fun u => ?_)
  · cases u
    simp
  · cases u
    simp

/-- The `n`-copy tensor power of a two-degree array: label tuples `Fin n → L`, degree tuples
`Deg (Fin n) (Fin n)` whose `k`-th coordinates are the base and direction multiplicities of copy
`k`, and coefficient `∏ k, a.coeff (l k) (single () (d.1 k), single () (d.2 k))`. -/
def nCopyArray {L : Type} (n : ℕ) (a : Graded ℂ L Unit Unit) :
    Graded ℂ (Fin n → L) (Fin n) (Fin n) where
  label := ⊥
  row := fun _ => (0 : Plane)
  tap := fun _ => (0 : Plane)
  score := 0
  coeff l d := ∏ k : Fin n, a.coeff (l k) (Finsupp.single () (d.1 k), Finsupp.single () (d.2 k))

/-- The degree tuple of a degree word. -/
def wordDeg {n : ℕ} (w : Word n (splitDeg n)) : Deg (Fin n) (Fin n) :=
  (Finsupp.equivFunOnFinite.symm (fun k => (w k).1 ()),
   Finsupp.equivFunOnFinite.symm (fun k => (w k).2 ()))

lemma wordDeg_injective {n : ℕ} : Function.Injective (wordDeg (n := n)) := by
  intro w w' h
  have h1 : ∀ k, (w k).1 () = (w' k).1 () := fun k => by
    have hk := congrArg (fun d : Deg (Fin n) (Fin n) => d.1 k) h
    simpa [wordDeg] using hk
  have h2 : ∀ k, (w k).2 () = (w' k).2 () := fun k => by
    have hk := congrArg (fun d : Deg (Fin n) (Fin n) => d.2 k) h
    simpa [wordDeg] using hk
  refine Word.ext fun k => ?_
  rw [← degUnitUnit_eq (w k), ← degUnitUnit_eq (w' k), h1 k, h2 k]

lemma nCopyArray_coeff_wordDeg {L : Type} (n : ℕ) (a : Graded ℂ L Unit Unit) (l : Fin n → L)
    (w : Word n (splitDeg n)) :
    (nCopyArray n a).coeff l (wordDeg w) = ∏ k : Fin n, a.coeff (l k) (w k) := by
  change (∏ k : Fin n, a.coeff (l k)
      (Finsupp.single () ((wordDeg w).1 k), Finsupp.single () ((wordDeg w).2 k))) = _
  refine Finset.prod_congr rfl fun k _ => ?_
  exact congrArg (a.coeff (l k)) (degUnitUnit_eq (w k))

/-- The word-sum identity for an arbitrary two-degree array. -/
lemma word_sum_twoDegArray {L : Type} (a : Graded ℂ L Unit Unit)
    (hzero : ∀ l d, d ≠ baseDeg → d ≠ dirDeg → a.coeff l d = 0) (n : ℕ) (i : Fin n → L) :
    (∑ w : Word n (splitDeg n), ∏ k : Fin n, a.coeff (i k) (w k)) =
      splitPower n 1 (fun l => a.coeff l baseDeg) (fun l => a.coeff l dirDeg) i := by
  have hc : ∀ l d, a.coeff l d =
      if d = baseDeg then a.coeff l baseDeg else if d = dirDeg then a.coeff l dirDeg else 0 := by
    intro l d
    by_cases h1 : d = baseDeg
    · rw [h1, ite_eq_left rfl]
    · by_cases h2 : d = dirDeg
      · rw [h2, ite_eq_right dirDeg_ne_baseDeg, ite_eq_left rfl]
      · rw [ite_eq_right h1, ite_eq_right h2, hzero l d h1 h2]
  have hcongr : (∑ w : Word n (splitDeg n), ∏ k : Fin n, a.coeff (i k) (w k)) =
      ∑ w : Word n (splitDeg n), ∏ k : Fin n,
        (if w k = baseDeg then a.coeff (i k) baseDeg
         else if w k = dirDeg then a.coeff (i k) dirDeg else 0) :=
    Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun k _ => hc (i k) (w k)
  rw [hcongr]
  exact word_sum_twoDeg (fun l => a.coeff l baseDeg) (fun l => a.coeff l dirDeg) n i

/-- The `n`-copy correlation array of a two-degree array with a weight `f` on label tuples: one
label, and at `corrDeg` the coefficient `splitDot f 1 A B`. -/
def nCorrArrayOf {L : Type} [Fintype L] (n : ℕ) (a : Graded ℂ L Unit Unit)
    (f : (Fin n → L) → ℤ) : Graded ℂ Unit Unit Unit where
  label := ⊥
  row := fun _ => (0 : Plane)
  tap := fun _ => (0 : Plane)
  score := 0
  coeff _ e :=
    if e = corrDeg then
      ∑ l : Fin n → L, (f l : ℂ) *
        splitPower n 1 (fun l => a.coeff l baseDeg) (fun l => a.coeff l dirDeg) l
    else 0

/-- The `n`-copy kernel: at the output degree `corrDeg` it keeps exactly the source degrees that
are degree tuples of words of total degree `(n − 1)·baseDeg + dirDeg`, with the integer multiplier
`f l`. -/
def nCopyKernel {L : Type} (n : ℕ) (f : (Fin n → L) → ℤ) (l : Fin n → L)
    (d : Deg (Fin n) (Fin n)) (e : Deg Unit Unit) (_ : Unit) : ℤ :=
  if e = corrDeg then
    if d ∈ (Finset.univ : Finset (Word n (splitDeg n))).image wordDeg then f l else 0
  else 0

/-- **The `n`-copy kernel identity.** -/
lemma nCorrArrayOf_coeff_eq_kernel {L : Type} [Fintype L] (n : ℕ) (a : Graded ℂ L Unit Unit)
    (hzero : ∀ l d, d ≠ baseDeg → d ≠ dirDeg → a.coeff l d = 0)
    (f : (Fin n → L) → ℤ) (e : Deg Unit Unit) :
    (nCorrArrayOf n a f).coeff () e =
      ∑ᶠ l : {l : Fin n → L // (fun _ => ()) l = ()},
        ∑ᶠ d : Deg (Fin n) (Fin n),
          (nCopyArray n a).coeff l.1 d * Int.castRingHom ℂ (nCopyKernel n f l.1 d e ()) := by
  have houter :
      (∑ᶠ l : {l : Fin n → L // (fun _ => ()) l = ()},
        ∑ᶠ d, (nCopyArray n a).coeff l.1 d * Int.castRingHom ℂ (nCopyKernel n f l.1 d e ())) =
      ∑ l : Fin n → L,
        ∑ᶠ d, (nCopyArray n a).coeff l d * Int.castRingHom ℂ (nCopyKernel n f l d e ()) := by
    rw [finsum_eq_sum_of_fintype]
    let ev : {l : Fin n → L // (fun _ => ()) l = ()} ≃ (Fin n → L) :=
      { toFun := fun l => l.1
        invFun := fun l => ⟨l, rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv ev _ _ (fun _ => rfl)
  rw [houter]
  by_cases he : e = corrDeg
  · rw [he]
    simp only [nCorrArrayOf, ↓reduceIte]
    symm
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsub : Function.support (fun d : Deg (Fin n) (Fin n) =>
        (nCopyArray n a).coeff l d * Int.castRingHom ℂ (nCopyKernel n f l d corrDeg ())) ⊆
        (Finset.univ : Finset (Word n (splitDeg n))).image wordDeg := by
      intro d hd
      by_contra hne
      have hne' : d ∉ (Finset.univ : Finset (Word n (splitDeg n))).image wordDeg := by
        simpa using hne
      exact hd (by simp [nCopyKernel, hne'])
    rw [finsum_eq_sum_of_support_subset _ hsub,
      Finset.sum_image (fun w _ w' _ h => wordDeg_injective h)]
    have hval : ∀ w : Word n (splitDeg n),
        (nCopyArray n a).coeff l (wordDeg w) *
          Int.castRingHom ℂ (nCopyKernel n f l (wordDeg w) corrDeg ()) =
        (f l : ℂ) * ∏ k : Fin n, a.coeff (l k) (w k) := by
      intro w
      rw [nCopyArray_coeff_wordDeg]
      have hk : nCopyKernel n f l (wordDeg w) corrDeg () = f l := by
        simp [nCopyKernel]
      rw [hk]
      simp only [Int.coe_castRingHom]
      ring
    simp_rw [hval, ← Finset.mul_sum]
    rw [word_sum_twoDegArray a hzero n l]
  · simp only [nCorrArrayOf, he, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun l _ => ?_
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    simp [nCopyKernel, he]

/-- **The `n`-copy correlation transform.**  For every `n`, the `n`-copy tensor power of a
two-degree array is the source of a `Transform` (the content of `Laws.kernel_copy`) whose output
is `nCorrArrayOf n a f`. -/
def nCorrTransform {L : Type} [Fintype L] (n : ℕ) (a : Graded ℂ L Unit Unit)
    (hzero : ∀ l d, d ≠ baseDeg → d ≠ dirDeg → a.coeff l d = 0)
    (f : (Fin n → L) → ℤ) (v : AbsoluteValue ℂ ℝ) (hv : IsNonarchimedean v) :
    Transform v (nCopyArray n a) (nCorrArrayOf n a f) 0 ℤ Unit where
  φ := Int.castRingHom ℂ
  hv := fun x => hv.apply_intCast_le_one (by simp) (by simp) (fun b => v.map_neg b)
  f := fun _ => ()
  B := ⊥
  hf := by
    have h : (⊥ : View Plane Unit).comap (fun _ : Fin n → L => ()) = ⊥ := by
      ext s x y
      simp
    rw [h]
    exact bot_le
  s := 0
  g := id
  hl := by
    intro s x y h
    exact h
  U := nCopyKernel n f
  hp := by
    refine ⟨{0}, 1, fun i z => if i = 0 then nCopyKernel n f z.1 z.2.1 z.2.2.1 z.2.2.2 else 1, ?_, ?_⟩
    · intro i
      by_cases hi : i = 0
      · subst hi
        intro x y h
        have h1 : x.1 = y.1 := h.1.2 rfl
        have h2 : x.2.1 = y.2.1 :=
          degreeView_rel_zero (nCopyArray n a) (fun _ => rfl) (fun _ => rfl) h.2.1
        have h3 : x.2.2.1 = y.2.2.1 :=
          degreeView_rel_zero (nCorrArrayOf n a f) (fun _ => rfl) (fun _ => rfl) h.2.2.1
        have h4 : x.2.2.2 = y.2.2.2 := (View.rel_atom 0 0 x.2.2.2 y.2.2.2).mp h.2.2.2 rfl
        simp [h1, h2, h3, h4]
      · intro x y _
        simp [hi]
    · intro z
      simp
  hfin := fun l e j =>
    (Finset.finite_toSet ((Finset.univ : Finset (Word n (splitDeg n))).image wordDeg)).subset
      fun d hd => by
        by_contra hne
        have hne' : d ∉ (Finset.univ : Finset (Word n (splitDeg n))).image wordDeg := hne
        exact hd (by simp [nCopyKernel, hne'])
  hcoeff := by
    intro l' e j
    cases l'
    cases j
    simp only [id_eq, ↓reduceIte]
    exact nCorrArrayOf_coeff_eq_kernel n a hzero f e
  hscore := by
    intro l d e j _
    simp [nCopyArray, nCorrArrayOf]

/-- `Transform.pressure` for the `n`-copy correlation transform. -/
theorem pressure_nCorrArrayOf_le {L : Type} [Fintype L] (n : ℕ) (a : Graded ℂ L Unit Unit)
    (hzero : ∀ l d, d ≠ baseDeg → d ≠ dirDeg → a.coeff l d = 0)
    (f : (Fin n → L) → ℤ) (v : AbsoluteValue ℂ ℝ) (hv : IsNonarchimedean v) (p : PlanePrice v) :
    (nCorrArrayOf n a f).pressure p ≤ (nCopyArray n a).pressure p := by
  have h := (nCorrTransform n a hzero f v hv).pressure p
  simpa using h

/-- The Item 159 array is a two-degree array. -/
lemma literalCharArray_coeff_eq_zero (U N : ℕ) (l : CharAtomIdx N) (d : Deg Unit Unit)
    (h1 : d ≠ baseDeg) (h2 : d ≠ dirDeg) : (literalCharArray U N).coeff l d = 0 := by
  simp [literalCharArray, h1, h2]

/-- The `n`-copy correlation array of the Item 159 legs and the MA10 sign probe. -/
def nCorrArray (U N n : ℕ) : Graded ℂ Unit Unit Unit :=
  nCorrArrayOf n (literalCharArray U N) (signProbe (charSign N) n)

/-- The coefficient of the `n`-copy correlation array at `corrDeg` is the `n`-copy split-power
bridge value `n(n − 1)·φ(N)·T^×(N)`. -/
theorem nCorrArray_coeff (U N n : ℕ) [Fact (1 < N)] :
    (nCorrArray U N n).coeff () corrDeg =
      (n * (n - 1) : ℂ) * (N.totient : ℂ) * (unitTypeIIAt U N : ℂ) := by
  simp only [nCorrArray, nCorrArrayOf, ↓reduceIte]
  have hA : (fun l : CharAtomIdx N => (literalCharArray U N).coeff l baseDeg) = bridgeA U N := by
    funext l
    exact literalCharArray_base U N l
  have hB : (fun l : CharAtomIdx N => (literalCharArray U N).coeff l dirDeg) = bridgeB N := by
    funext l
    exact literalCharArray_dir U N l
  rw [hA, hB]
  exact sign_normalized_bridge U N n

/-- **The `n`-copy split-power form is a sector value.**  The one-copy sector of the `n`-copy
correlation array at `corrDeg` is exactly `n(n − 1)·φ(N)·T^×(N)`. -/
theorem nCorrArray_sector (U N n : ℕ) [Fact (1 < N)] (z : (Fin 1 → Unit) × Word 1 corrDeg) :
    (nCorrArray U N n).sector 1 corrDeg z =
      (n * (n - 1) : ℂ) * (N.totient : ℂ) * (unitTypeIIAt U N : ℂ) := by
  have hz : z.2 default = corrDeg := by
    have h := z.2.sum_eq
    rwa [Fintype.sum_unique] at h
  have hl : z.1 default = () := Subsingleton.elim _ _
  rw [Graded.sector_apply, Fintype.prod_unique, hz, hl]
  exact nCorrArray_coeff U N n

/-- The degree tuple of the all-base word. -/
def baseWordDeg (n : ℕ) : Deg (Fin n) (Fin n) :=
  (Finsupp.equivFunOnFinite.symm (fun _ => 1), Finsupp.equivFunOnFinite.symm (fun _ => 0))

lemma baseDeg_eq_pair : (Finsupp.single () 1, Finsupp.single () 0) = baseDeg := by
  simp [baseDeg]

/-- Under the Item 160 valuation the `n`-copy source has pressure `0`: the `n`-copy sector at the
unit label and the all-base degree is `1`. -/
theorem nCopyArray_pressure_eq_zero (U N n : ℕ) (p : PlanePrice literalAV) :
    (nCopyArray n (literalCharArray U N)).pressure p = 0 := by
  refine pressure_eq_zero_literalAV p (nCopyArray n (literalCharArray U N)) rfl (fun _ => rfl)
    (fun _ => rfl) rfl (n := 1) (d := baseWordDeg n) Nat.zero_lt_one ?_
  intro h0
  let z : (Fin 1 → Fin n → CharAtomIdx N) × Word 1 (baseWordDeg n) :=
    (fun _ => fun _ => none, ⟨fun _ => baseWordDeg n, by simp⟩)
  have h1 := congrFun h0 z
  rw [Graded.sector_apply, Fintype.prod_unique] at h1
  dsimp only [z] at h1
  simp only [nCopyArray, baseWordDeg, Finsupp.coe_equivFunOnFinite_symm, baseDeg_eq_pair,
    literalCharArray_base, bridgeA, Finset.prod_const_one] at h1
  exact one_ne_zero h1

/-- For every nonarchimedean absolute value `v` and every `p : PlanePrice v`, the pressure of the
`n`-copy correlation encoding is at most the pressure of the `n`-copy source. -/
theorem nCorrArray_pressure_le (U N n : ℕ) (v : AbsoluteValue ℂ ℝ) (hv : IsNonarchimedean v)
    (p : PlanePrice v) :
    (nCorrArray U N n).pressure p ≤ (nCopyArray n (literalCharArray U N)).pressure p :=
  pressure_nCorrArrayOf_le n (literalCharArray U N) (literalCharArray_coeff_eq_zero U N)
    (signProbe (charSign N) n) v hv p

/-- With the Item 160 valuation the pressure of the `n`-copy correlation encoding is at most `0`. -/
theorem nCorrArray_pressure_le_zero (U N n : ℕ) (p : PlanePrice literalAV) :
    (nCorrArray U N n).pressure p ≤ 0 := by
  have h := nCorrArray_pressure_le U N n literalAV literalAV_isNonarchimedean p
  rw [nCopyArray_pressure_eq_zero U N n p] at h
  exact h

/-- **The pressure of the `n`-copy correlation encoding is exactly `0`** whenever `n ≥ 2` and the
correlation is nonzero, for every price over the Item 160 valuation. -/
theorem nCorrArray_pressure_eq_zero (U N n : ℕ) [Fact (1 < N)] (hn : 2 ≤ n)
    (p : PlanePrice literalAV) (h : unitTypeIIAt U N ≠ 0) :
    (nCorrArray U N n).pressure p = 0 := by
  refine pressure_eq_zero_literalAV p (nCorrArray U N n) rfl (fun _ => rfl) (fun _ => rfl) rfl
    Nat.zero_lt_one (d := corrDeg) ?_
  intro h0
  have h1 := congrFun h0 corrSectorOne
  rw [nCorrArray_sector U N n corrSectorOne] at h1
  have hN : 0 < N := by
    have h1' : 1 < N := Fact.out
    omega
  have hnn : (n * (n - 1) : ℂ) ≠ 0 := by
    have h : (n * (n - 1) : ℕ) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hcast : (n * (n - 1) : ℂ) = ((n * (n - 1) : ℕ) : ℂ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast]
    exact Nat.cast_ne_zero.mpr h
  exact mul_ne_zero (mul_ne_zero hnn (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hN).ne'))
    (Complex.ofReal_ne_zero.mpr h) h1

end

end B1B1Port.MA23

#print axioms B1B1Port.MA23.cost_eq_zero_literalAV
#print axioms B1B1Port.MA23.rate_eq_zero_literalAV
#print axioms B1B1Port.MA23.pressure_eq_zero_literalAV
#print axioms B1B1Port.MA23.pressure_literalAV_eq
#print axioms B1B1Port.MA23.word_sum_twoDeg
#print axioms B1B1Port.MA23.sectorSum_twoDegArray
#print axioms B1B1Port.MA23.sectorSum_literalCharArray
#print axioms B1B1Port.MA23.literalCharArray_rate_splitDeg
#print axioms B1B1Port.MA23.corrArray_coeff
#print axioms B1B1Port.MA23.corrArray_sector
#print axioms B1B1Port.MA23.corrArray_sector_rawTypeII
#print axioms B1B1Port.MA23.corrArrayOf_coeff_eq_kernel
#print axioms B1B1Port.MA23.corrTransform
#print axioms B1B1Port.MA23.pressure_corrArrayOf_le
#print axioms B1B1Port.MA23.pressure_corrArray_le
#print axioms B1B1Port.MA23.corrArray_pressure_le_zero
#print axioms B1B1Port.MA23.corrArray_pressure_eq_zero
#print axioms B1B1Port.MA23.corrArray_pressure_eq_zero_iff
#print axioms B1B1Port.MA23.corrArrayOf_scaleCoeff
#print axioms B1B1Port.MA23.corrArray_scalable
#print axioms B1B1Port.MA23.nCorrArrayOf_coeff_eq_kernel
#print axioms B1B1Port.MA23.nCorrTransform
#print axioms B1B1Port.MA23.pressure_nCorrArrayOf_le
#print axioms B1B1Port.MA23.nCorrArray_coeff
#print axioms B1B1Port.MA23.nCorrArray_sector
#print axioms B1B1Port.MA23.nCopyArray_pressure_eq_zero
#print axioms B1B1Port.MA23.nCorrArray_pressure_le
#print axioms B1B1Port.MA23.nCorrArray_pressure_le_zero
#print axioms B1B1Port.MA23.nCorrArray_pressure_eq_zero
