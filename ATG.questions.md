# ATG question — all-conjugates TP-cheapness at w−g and w+d

**Node:** `MA2 §4` (the label used in the project; this file is self-contained and refers to no
other document).

**How to read this file.** It is self-contained: no repository, code, or external reference is
available beyond what is written here. §1–§3 reproduce, verbatim and with proofs omitted, the
definitions of the tensor-price framework in which the question is posed (a Lean 4 library,
toolchain `v4.34.1`; the identifiers are the library's own). §4 defines the arithmetic atoms.
§5 lists what is already known; items marked **[K]** are kernel-checked against exactly the
definitions of §1–§3, items marked **[P]** are paper-level with a proof sketch. §6 poses the
questions and §7 says what a satisfactory answer looks like.

---

## 0. Bottom line

1. **What MA2 §4 asks.** After the house bounds, the remaining `Atom` condition is a price
   condition: for a chosen instance (layout `L`, lift `E`, integral target `Y`, parameters
   `w, g, d, h, B, θ`), the **base atom** `a` must satisfy `TP L (E.act (σ ∘ a)) (w − g)` for
   **every** embedding `σ : qbar →+* ℂ`, and the **direction atom** `b` must satisfy
   `TP L (E.act (σ ∘ b)) (w + d)` for every `σ` (and, for a Laurent lift, for every nonzero
   evaluation parameter `t`). `TP` is an asymptotic exact tensor-supply condition, not a norm
   or magnitude estimate; no house bound and no GRH estimate implies it.
2. **Both conditions are genuine.** `TP` is an *upper* bound on price and is monotone
   **upward** in the price. The assembler's own hypothesis `∀ T, TP L (E.act T) (w + h)` with
   `d ≤ h` therefore does **not** give the direction bound at `w + d`; the inequality runs the
   wrong way. See §5.2.
3. **Stated literally, the base condition is vacuous.** An atom with a zero coordinate is
   cheap at *every* price (negative prices included) in a valid instance whose lift reads only
   that coordinate **[K]**, §5.3. The prime-power base atom has many zero coordinates. The
   question only becomes non-trivial with a non-degeneracy condition on the lift; the natural
   one is that the lift is **faithful** (its row map is surjective), so that the lifted tensor
   determines the atom.
4. **On one wire the price is exactly `dist(s,t)·log₂(rank)`.** §5.4, both directions. Hence on
   a single-wire layout the direction condition at `w + d` is automatic, and the base condition
   at `w − g` is exactly a rank condition, `rank ≤ |A|·2^(−g/d)`, on the lifted matrix.
5. **With a padded alphabet and a faithful lift, the natural atoms do satisfy both conditions
   in all conjugates.** §5.7 gives the construction; it is claimed, not yet checked.
6. **Cheapness is not free of consequences.** The cheap base locus is a Zariski-closed cone
   with empty interior (§5.5) and must be grid-free at the copy number used (§5.6). In the
   construction of §5.7 it contains a positive-dimensional affine subspace through the atom,
   and the resulting constraint on the probe is incompatible with a bridge-supported probe
   (§5.8). So the real content of the MA2 §4 obligation is the interaction between the cheap
   locus and the probe, not the price inequality by itself.
7. **What is asked:** Q1–Q6 in §6.

---

## 1. The tensor-price framework (definitions, verbatim)

### 1.1 Sites, layouts, tensors

```lean
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Format size in bits. For empty (or infinite) types this defaults to 0. -/
def bits (X : Type) : ℝ := Real.logb 2 (Nat.card X)

/-- Half the perimeter. -/
def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2

structure Layout (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, rel s x (f s)

/-- Everything at a single site. -/
def Layout.atom (s : S) (X : Type) : Layout S X where
  rel t x y := t = s → x = y
  -- (equivalence / separate / glue: the canonical proofs)

def Layout.prod (L : Layout S X) (M : Layout S Y) : Layout S (X × Y) where
  rel s a b := L.rel s a.1 b.1 ∧ M.rel s a.2 b.2

def Layout.pi {A : I → Type} (L : ∀ i, Layout S (A i)) : Layout S (∀ i, A i) where
  rel s a b := ∀ i, (L i).rel s (a i) (b i)

abbrev Layout.pow (L : Layout S X) (n : ℕ) : Layout S (Fin n → X) := pi (fun _ => L)
abbrev Layout.wire (s t : S) (X : Type) := (atom s X).prod (atom t X)
abbrev Layout.triple (s t u : S) (X : Type) := (atom s X).prod (wire t u X)
abbrev Layout.shared (f : I → S) (X : Type) := pi (fun i => atom (f i) X)

def Layout.supp : Set S := {s | ∃ x y, ¬ L.rel s x y}

/-- A function depending only on the site `s`. -/
def Layout.At (s : S) (f : X → K) : Prop := ∀ x y, L.rel s x y → f x = f y

/-- A reindexing function that acts independently at each site. -/
def Layout.Local (f : X → Y) : Prop := ∀ s, ∀ ⦃x y⦄, L.rel s x y → M.rel s (f x) (f y)

/-- A pure (simple) tensor: a finite product of site-local functions times a scalar. -/
def Layout.Pure [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K), (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x

/-- Restriction in the direction `T` → `U`: apply a product of site-local linear maps to `T`. -/
def Layout.Res (L : Layout S X) [CommSemiring K] (T : X → K)
    (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x,y)

def tmul [Mul K] (T : X → K) (U : Y → K) : X × Y → K := fun p => T p.1 * U p.2
def tpi [Fintype I] {A : I → Type} [CommMonoid K] (T : ∀ i, A i → K) : (∀ i, A i) → K :=
  fun x => ∏ i, T i (x i)
abbrev tpow [CommMonoid K] (T : X → K) (n : ℕ) : (Fin n → X) → K := tpi (fun _ => T)

def wire (X K : Type) [Zero K] [One K] : X × X → K := fun p => if p.1 = p.2 then 1 else 0
def triple (X K : Type) [Zero K] [One K] : X × X × X → K :=
  fun p => if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0
def shared (I X K : Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j, p i = p j then 1 else 0
```

A tensor on a layout `L : Layout S X` is a function `T : X → ℂ`. `S` is the set of sites; in
this question `S = Plane` with the Euclidean distance. The layout says, for each site `s`,
which coordinates of `X` "live at" `s`: two indices `x, y : X` are `rel s`-equivalent when
they agree on the data at site `s`. The support `L.supp` is the set of sites where the layout
actually distinguishes indices.

### 1.2 Wire networks, exact supply, short supply, TP

```lean
structure Wires (S : Type) where
  E : Type
  [finE : Fintype E]
  src : E → S
  dst : E → S
  alphabet : E → Type
  [finA : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]

abbrev Wires.Index := ∀ i, W.alphabet i × W.alphabet i
def Wires.layout : Layout S W.Index :=
  Layout.pi fun i => Layout.wire (W.src i) (W.dst i) (W.alphabet i)
def Wires.tensor (K : Type) [CommSemiring K] : W.Index → K := tpi fun i => wire (W.alphabet i) K
def Wires.cost [Dist S] : ℝ := ∑ i, dist (W.src i) (W.dst i) * bits (W.alphabet i)

/-- Exact restriction of wires costing at most `p`. -/
def Supply (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∃ W : Wires S, W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T

/-- Short sum of exact supplies; `r` is the log-cardinality budget (bits). -/
def ShortSupply (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → X → ℂ),
    (Fintype.card I : ℝ) ≤ (2 : ℝ)^r ∧ (∀ i, Supply L (U i) p) ∧ T = ∑ i, U i

/-- Tensor price upper bound, via asymptotic supply. -/
def TP (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ShortSupply (L.pow n) (tpow T n) ((p + ε) * n) (ε * n)

/-- Upper bound on price per bit to share a label among sites in `A`. -/
structure Width (A : Set S) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  tp {I : Type} [Finite I] (f : I → S) (hf : ∀ i, f i ∈ A)
    (X : Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w * bits X)
```

In words: `Supply L T p` says that `T` is obtained from a finite wire network (wires between
sites of `S`, each carrying a finite label alphabet, auxiliary sites allowed anywhere) of
total cost `Σ dist·bits ≤ p` by a product of site-local linear maps. `ShortSupply L T p r`
adds that `T` is a sum of at most `2^r` such tensors. `TP L T p` says that the `n`-th tensor
power `tpow T n` on `L.pow n` is a sum of at most `2^(εn)` tensors, each supplied at cost at
most `(p+ε)n`, for every `ε > 0` and all large `n`. Note that in `L.pow n` all `n` copies of
the layout live at the *same* sites.

### 1.3 Targets and the robust price obstruction

```lean
inductive IsTarget : {X : Type} → Layout Plane X → (X → ℂ) → ℝ → Prop where
  | wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b * bits A)
  | triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A)
  | prod {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {p q : ℝ}
      (hT : IsTarget L T p) (hU : IsTarget M U q) :
      IsTarget (L.prod M) (tmul T U) (p + q)
  | pi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout Plane (X i)}
      {T : ∀ i, X i → ℂ} {w : I → ℝ}
      (h : ∀ i, IsTarget (L i) (T i) (w i)) :
      IsTarget (Layout.pi L) (tpi T) (∑ i, w i)
  | reindex {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {w : ℝ}
      (h : IsTarget L T w) (e : Z ≃ X)
      (he : ∀ s x y, M.rel s x y ↔ L.rel s (e x) (e y))
      (hU : ∀ z, U z = T (e z)) :
      IsTarget M U w

class RobustPrice : Prop where
  obstruction {X : Type} [Fintype X] {L : Layout Plane X}
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w)
    {u v : ℕ} {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ Z D : (Fin n → X) → ℂ,
        TP (L.pow n) Z ((w - g) * n) ∧
        TP (L.pow n) D ((w + h) * n) ∧
        (∀ x, ∃ c : ℤ, Z x = (c : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ c : ℤ, D x = (2 : ℂ)^(v*n) * c) ∧
        ∑ x, ‖tpow Y n x - Z x - D x‖ ≤ ((2 : ℝ)^n)⁻¹
```

So an `IsTarget` layout is, up to reindexing, a finite product of wires and triples in the
plane, the target tensor is the corresponding product of wire/triple indicators, and its
nominal price is the sum of `dist·bits` (wires) and `perim3·bits` (triples).

### 1.4 Atoms, lifts, and the assembler

```lean
/-- Algebraic-integer atom. `Cheap` will be a price bound, tested in all conjugates. -/
structure Atom (Cheap : (I → ℂ) → ℝ → Prop) (B p : ℝ) (T : I → qbar) : Prop where
  integral (i : I) : IsIntegral ℤ (T i)
  house (σ : qbar →+* ℂ) (i : I) : ‖σ (T i)‖ ≤ (2 : ℝ) ^ B
  cheap (σ : qbar →+* ℂ) : Cheap (σ ∘ T) p

/-- A lift from a raw format to a tensor format; the lift reads a single entry at a time. -/
structure EntryLift (I X : Type) where
  row : X → I
  sign : X → ℤ
  bound (x : X) : |sign x| ≤ 1

def EntryLift.act (E : EntryLift I X) (T : I → ℂ) : X → ℂ :=
  fun x => E.sign x * T (E.row x)

structure LaurentLift (I X : Type) extends EntryLift I X where
  degree : X → ℤ

def LaurentLift.eval (t : ℂ) (T : I → ℂ) : X → ℂ :=
  fun x => t ^ E.degree x * E.sign x * T (E.row x)
def LaurentLift.leading (T : I → ℂ) : X → ℂ :=
  fun x => if E.degree x = 0 then E.sign x * T (E.row x) else 0
def LaurentLift.Price (L : Layout Plane X) (T : I → ℂ) (p : ℝ) : Prop :=
  ∀ t : ℂ, t ≠ 0 → TP L (E.eval t T) p

/-- Arithmetic price obstruction, assembly node. Estimates use bits. -/
class Multiplicity : Prop where
  lift {I X : Type} [Finite I] {L : Layout Plane X}
      {E : EntryLift I X} {Y : I → ℤ} {w : ℝ}
      (hY : IsTarget L (E.act fun i => Y i) w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 100 ≤ B)
      (hI : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T : I → ℂ, TP L (E.act T) (w + h))
      (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
      (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → I) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : I → qbar, Atom (fun T => TP L (E.act T)) B (w-g) a →
        Atom (fun T => TP L (E.act T)) B (w+d) b → PairVanishes f θ a b
```

`Multiplicity.assemblyStep` and `LaurentMultiplicity.assemblyStep` are proved in the library
from `[Arith.TransferLaws] [RobustPrice]`, so `Multiplicity.lift` is available as a theorem
under those two typeclass hypotheses (`RobustPrice` is the shared-label price obstruction
stated in §1.3). The `Multiplicity.lift` conclusion is the object this question is about.

**An instance** is a tuple `(I, X, L, E, Y, w, h, g, d, B, θ)` satisfying the hypotheses of
`Multiplicity.lift`. Its **cheap loci** are

```text
cheapBase = { a : I → qbar | Atom (fun T => TP L (E.act T)) B (w − g) a }
cheapDir  = { b : I → qbar | Atom (fun T => TP L (E.act T)) B (w + d) b }
```

### 1.5 Split powers and the probe conclusion

```lean
/-- Coefficient of degree `j` in `(a+t*b)^{⊗ n}`. -/
def splitPower (n j : ℕ) (a b : I → R) (i : Fin n → I) : R :=
  (∏ k, (C (a (i k)) + X * C (b (i k)))).coeff j

/-- Pair a split power with an integral functional `f`. -/
def splitDot (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) : R :=
  ∑ i, (f i : R) * splitPower n j a b i

/-- Vanishing to order strictly greater than `θ*n` at `a` in direction `b`. -/
def PairVanishes (f : (Fin n → I) → ℤ) (θ : ℝ) (a b : I → R) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ θ * n → splitDot f j a b = 0
```

Thus `splitDot f 0 a b = Σ_i f(i)·∏_k a(i_k) =: F(a)` is a multilinear form of degree `n` in
the coordinates of `a`, and `PairVanishes f θ a b` says that `F(a + t·b)` has a zero of order
`> θ·n` at `t = 0`.

---

## 2. The calculus of TP (what is available)

All of the following are proved in the library for the definitions of §1.

**Supply and short supply.** `Wires.supply`; `Supply.mono`, `Supply.res`, `Supply.pull`,
`Supply.map`, `Supply.tmul`, `Supply.mul`, `supply_prod`, `supply_tpi`, `Supply.tpow`
(`Supply L T p → Supply (L.pow n) (tpow T n) (n·p)`); `Layout.Pure.supply` (pure tensors cost
`0`); `supply_wire`; `Supply.short`; `ShortSupply.zero`, `.mono`, `.map`, `.res`, `.pull`,
`.tmul`, `.mul`, `.prod`, `.sum`, `.format` (`ShortSupply L T 0 (bits X)` for every `T`),
`.word`, `.pow_add`, `.pow_mul`.

**TP rules.**

```text
TP.mono      : TP L T p → p ≤ q → TP L T q                (price is an upper bound)
TP.zero      : TP L 0 p                                    (the zero tensor, every price)
TP.const     : TP L (fun _ => c) 0
TP.smul      : TP L T p → TP L (c • T) p                   (scalar multiples are free)
TP.mul/tmul  : TP L T p → TP M U q → TP (L.prod M) (tmul T U) (p+q)
TP.tpi/tpow  : TP L T p → TP (L.pow n) (tpow T n) (n·p)
TP.pull      : TP L T p → M.Local L f → TP M (T ∘ f) p
TP.res       : TP L T p → L.Res T M U → TP M U p
TP.contract  : TP (L.prod M) V p → TP L (fun x => Σ y, V (x,y)) p    (sum out an index, free)
TP.trace     : … → TP L (fun x => Σ y, V (x,y,y)) (p + dist s t * bits Y)
TP.send/move : … → TP L … (p + dist s t * bits Y)          (move data between sites)
Layout.At.tp : L.At s T → TP L T 0 ;  Layout.Pure.tp : L.Pure T → TP L T 0
tp_wire      : TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X)
tp_triple    : TP (Layout.triple a b c X) (triple X ℂ) (perim3 a b c * bits X)
TP.sum       : Width L.supp w → (∀ i, TP L (T i) p) → TP L (Σ_i T i) (p + w * bits I)
TP.sum_finset: Width L.supp w → (∀ i ∈ s, TP L (T i) p) → TP L (Σ_{i∈s} T i) (p + w * logb 2 s.card)
TP.sum_sharp : Width L.supp w → 0 < w → (∀ i, TP L (T i) (p i)) →
               Σ_i 2^(p i / w) ≤ 2^(q / w) → TP L (Σ_i T i) q
TP.sum_res   : TP L T p → Width (L.supp ∪ M.supp) w → (∀ i, L.Res T M (U i)) →
               TP M (Σ_i U i) (p + w * bits I)
tp_format    : Width L.supp w → TP L T (w * bits X)       (every tensor on a finite format)
TP.of_mem_zcl: the price sublevel {T | TP L T p} is Zariski closed;  isClosed_tp: it is closed
tp_of_blocks : block criterion (subexponentially many summands, each cheap at (p+ε)·n)
```

**Width.** `width_empty : Width ∅ 0`; `width_singleton : Width {a} 0`;
`width_pair : Width {a,b} (dist a b)`; `width_triangle : Width {a,b,c} (perim3 a b c)`;
`width_quad`; `width_polygon`; `exists_width` (every finite set of sites has a width);
`Width.mono`, `Width.subset`.

**Targets.** `IsTarget.pow`, `IsTarget.finite`, `IsTarget.zero_or_one` (every value of an
`IsTarget` tensor is `0` or `1`), `IsTarget.exists_one`, `IsTarget.nonempty`,
`IsTarget.ne_zero`, `Wires.isTarget`.

**Rate condition.** `2·d·θ + 400·√θ ≤ g/2` together with `g ≤ d` forces `θ < 1/4` and

```latex
d\ \ge\ \frac{400\sqrt{\theta}}{\tfrac12-2\theta}.
```

On a single wire, `Width L.supp 100` requires `d ≤ 100` (the support is the pair of
endpoints, whose width is their distance), hence `θ ≤ 0.0139`, and a first-derivative readout
(`j = 1 ≤ θ·n`) needs `n ≥ 72`.

---

## 3. How TP is consumed

The library turns the cheapness of an atom pair into the vanishing of the probe, as follows
(statements verbatim, proofs omitted).

```lean
/-- The cheap-span test used by the probe (apart from symmetry). -/
def cheapTest (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ)
    (n : ℕ) (T : (Fin n → I) → ℂ) : Prop :=
  ∀ t, t ≠ 0 → TP (L.pow n) (E.power n t T) ((w - g/2)*n)

def cheapSpan (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ) (n : ℕ) :
    Submodule ℂ ((Fin n → I) → ℂ) :=
  Submodule.span ℂ {T | IsSymmetric T ∧ cheapTest L E w g n T}

lemma cheap_split [Finite X]
    (hwidth : Width L.supp 100)
    (hg : 0 < g) (hgd : g ≤ d)
    (hθ : 0 ≤ θ) (hrate : 2*d*θ + 400*√θ ≤ g/2)
    {a b : I → ℂ}
    (ha : E.Price L a (w-g)) (hb : E.Price L b (w+d))
    (hj : (j:ℝ) ≤ θ * n) (hjn : j ≤ n) :
    cheapTest L E w g n (splitPower n j a b)

lemma pair_vanishes [Fintype I] [Finite X]
    (hwidth : Width L.supp 100) (hg : 0 < g) (hgd : g ≤ d) (hθ : 0 ≤ θ)
    (hrate : 2*d*θ + 400*√θ ≤ g/2)
    {H : ℝ} (p : Probe I Y (cheapTest L E w g) (B+1) H)
    (a b : I → qbar)
    (ha : Atom (E.Price L) B (w-g) a)
    (hb : Atom (E.Price L) B (w+d) b) :
    PairVanishes p.f θ a b
```

Here, for `T : (Fin n → I) → ℂ` and `x : Fin n → X`,
`E.power n t T x = t ^ (Σ_k E.degree (x k)) * (∏_k E.sign (x k)) * T (E.row ∘ x)` is the lift
applied letterwise, and `Probe` is the interface "small integral functional, nonzero on the
target power, annihilating every symmetric algebraic-integer tensor of bounded house whose
every conjugate is cheap". The two prices `w − g` and `w + d` enter only through
`cheap_split`: the base atom at `w − g`, the direction at `w + d`, and the entropy of the
`C(n,j)` words pays for the difference `2·d·θ + 400·√θ`.

The downstream consumer is the local estimate

```text
norm_splitDot_step :  hvan : 0 < P → ∀ t, PairVanishes f θ' (a − e) (b + t·e),
                      ‖e i‖ ≤ exp (H − P)  ⟹  ‖splitDot f j a b‖ ≤ exp((c(D+F+4)+H−(θ'−θ)P)·n)
PairVanishes.far    :  PairVanishes f θ a (Y − a), splitDot f 0 Y 0 ≠ 0, D+F+4+H < θ·P
                      ⟹  ¬ (∀ i, ‖Y i − a i‖ ≤ exp (H − P))
```

where `D ≥ log (card I)`, `F` bounds the coefficients of `f`, and `H` bounds the coordinates.
So the framework is used by choosing a **cheap base atom `a₀`** (in all conjugates), a
direction `b₀` (in all conjugates), and reading out at a nearby point `a = a₀ + e`.

---

## 4. The arithmetic atoms

Fix an even integer `N ≥ 4`, `U = ⌊N^{1/5}⌋`, and the truncated Möbius weight

```latex
a_m=\sum_{d\mid m,\ d>U}\mu(d)\in\mathbb Z .
```

Write `TPairs = {(m,n) : U < m, U < n, 2mn < N}` and `R = {s : N/2 < s < N}`. For a Dirichlet
character `χ` modulo `N` (values `0` on nonunits, roots of unity on units), the prime-power
components are

```latex
A_\chi(r)=\sum_{(m,n)\in \mathrm{TPairs},\ n=r} a_m\,\chi(mn),
\qquad
B_\chi(s)=
\begin{cases}
\chi(s), & s\in R,\\
0, & s\notin R .
\end{cases}
```

They recover the weighted character sums exactly,

```latex
D_\chi=\sum_r\Lambda(r)A_\chi(r),\qquad
P_\chi=\sum_s\Lambda(s)B_\chi(s),\qquad
D_\chi\,\overline{P_\chi}
 =\sum_{r,s}\Lambda(r)\Lambda(s)\,A_\chi(r)\,\overline{B_\chi(s)} ,
```

and the Type-II sum is `rawTypeII N = Σ_{(m,n) ∈ TPairs} a_m Λ(n) Λ(N − mn)`; the
unit-restricted version `T^×(N)` (the terms with `(N − mn, N) = 1`) satisfies
`Σ_χ χ(−1) D_χ conj(P_χ) = φ(N)·T^×(N)`.

**What is already proved about these atoms** (uniformly in `χ, r, s` and in every embedding
`σ : qbar →+* ℂ`):

* every `A_χ(r)`, `B_χ(s)`, `conj B_χ(s)` is an algebraic integer;
* `‖σ(A_χ(r))‖ ≤ Σ_{m : (m,r) ∈ TPairs} |a_m| ≤ Σ_{m ≤ N} |a_m| ≤ N(N+1)/2`, so the house
  parameter `B = 2·log₂ N` works for the base atom;
* `‖σ(B_χ(s))‖ ≤ 1` and `‖σ(conj B_χ(s))‖ ≤ 1`, so `B = 0` works for the direction atom;
* in the **split format** with index `((m,n), d)`, `d | m`, `d > U`, and coordinate
  `μ(d)·χ(mn)`, every coordinate has house at most `1`, and the coordinates sum to `A_χ(r)`;
* the literal atom `a(χ) = D_χ`, `b(χ) = conj P_χ` is **not** covered: its coordinates contain
  `Λ(r) = log p`, which is transcendental, so it has no house and is not an algebraic integer.

**Galois action.** The coordinates lie in `ℚ(ζ_N)`. For `k ∈ (ℤ/N)^×`, the automorphism
`σ_k : ζ_N ↦ ζ_N^k` satisfies

```latex
\sigma_k\bigl(\chi(n)\bigr)=\chi(n)^k=\chi^k(n),\qquad
\sigma_k\bigl(A_\chi(r)\bigr)=A_{\chi^k}(r),\qquad
\sigma_k\bigl(B_\chi(s)\bigr)=B_{\chi^k}(s).
```

So "all conjugates" for the prime-power atom means "all power characters `χ^k`",
`k ∈ (ℤ/N)^×` (complex conjugation is `k = −1`).

**Zero coordinates.** `A_χ(r) = 0` for every `χ` as soon as `r > N/(2(U+1))` (there is no
`m > U` with `2mr < N`); `B_χ(s) = 0` for `s ∉ R`; and `χ(n) = 0` for `(n,N) > 1`.

**The root-degree atom** (an alternative encoding that is also algebraic-integer): for
`r ≥ 1`, on `I = Q ⊕ P ⊕ {1}`,

```latex
a_r(q)=q^{1/r}-1,\qquad a_r(p)=a_r(1)=1,\qquad
b_r(p)=p^{1/r}-1,\qquad b_r(q)=b_r(1)=0 ,
```

with house `log₂(N^{1/r}+1)` and conjugates `ζ_r^k q^{1/r} − 1`. Its bridge readout is
`splitDot f 1 a_r b_r = Σ_{q,p} f_{qp}(q^{1/r}−1)(p^{1/r}−1)` for `f` supported on the words
with exactly one `Q` and one `P` coordinate.

The framework needs both legs on one finite index set `I`; any finite `I` carrying both (for
instance `I = Chars(N) × {0,…,N} × {base, dir}`) is allowed.

---

## 5. What is known

### 5.1 Immediate facts [K]

* `TP L 0 p` for every `p`; `TP L (fun _ => c) 0`; `TP L (c • T) p` whenever `TP L T p`.
* `TP L T p → p ≤ q → TP L T q`. Cheapness is monotone **upward** in the price.
* `Wires.cost ≥ 0`; `Supply L T p` is impossible for `p < 0`; `ShortSupply L T p r` with
  `p < 0` has no summands, so `T = 0`; hence
  `TP L T p ∧ p < 0 ⟹ T = 0`. At a negative price the cheap tensors are exactly the zero
  tensor.
* `IsTarget L Y w ⟹ 0 ≤ w` and `Y x ∈ {0,1}` for every `x`, and `Y ≠ 0`.
* The hypotheses of `Multiplicity.lift` force `0 ≤ w`, `0 ≤ w + h`, and `∃ x, E.sign x ≠ 0`.
  They do **not** force `0 ≤ w − g`: a realizable instance with `w − g < 0` exists.
* The zero atom `fun _ => 0` lies in `cheapBase` and in `cheapDir` at every price, after any
  entry or Laurent lift.
* With the identity lift, the all-ones atom is cheap at price `p` exactly when `0 ≤ B` and
  `0 ≤ p`.

### 5.2 The direction condition at `w + d` is not free

`hexpensive` says `TP L (E.act T) (w + h)` for every `T`, and `d ≤ h`, so `w + d ≤ w + h`.
Since `TP.mono` only allows *increasing* the price, `hexpensive` gives nothing at `w + d`.
The direction condition is a genuine price condition at a price only slightly above the
target price `w`. (The same holds for the Laurent lift: `E.Price L T (w+h)` is a statement at
`w + h`, not at `w + d`.)

### 5.3 Degenerate lifts make the base condition vacuous [K]

Let `L = Layout.wire s t A` with `s ≠ t`, and let `i₀ ∈ I`. Define the **constant lift**
`E : EntryLift I (A × A)` by `row x = i₀` and `sign x = 1` if `x.1 = x.2`, `0` otherwise, and
take `Y ≡ 1`. Then:

* `E.act Y = wire A ℂ`, so `IsTarget L (E.act Y) (dist s t · bits A)`;
* every tensor `T` satisfies `TP L (E.act T) (dist s t · bits A)`, so `hexpensive` holds;
* if `a i₀ = 0`, then `E.act (σ ∘ a) = 0` for every `σ`, so every integral `a` of house
  `≤ 2^B` with `a i₀ = 0` lies in `cheapBase` at **every** price (negative prices included),
  and every integral `b` of house `≤ 2^B` lies in `cheapDir` at `w ≤ w + d`.

Consequently **any atom with a zero coordinate satisfies the MA2 §4 base condition in some
valid instance.** The prime-power base atom has zero coordinates (§4). The literal question
is therefore vacuous unless a non-degeneracy condition is imposed; the natural one is that
the lift is **faithful**, i.e. `row : X → I` is surjective, so that `E.act` is injective on
atoms and the lifted tensor determines the atom.

### 5.4 The price on a single wire

Let `L = Layout.wire s t A` with `s ≠ t`, `|A| ≥ 2`, `d = dist s t`, and let `T : A × A → ℂ`
be a tensor, viewed as the `|A| × |A|` matrix `M_T(i,j) = T(i,j)`.

* **(upper bound) [K]** `T` is a sum of `rank M_T` pure tensors (a rank decomposition
  `T = Σ_{k < rank} u_k ⊗ v_k`, each summand a product of a site-`s` function and a site-`t`
  function), and `Width L.supp d` holds (`width_pair`), so
  `TP L T (d · log₂ (rank M_T))` by `TP.sum`. The two ingredients are kernel-checked against
  the definitions of §1: a product `x ↦ u x.1 · v x.2` is pure on the wire layout, and a sum
  of `|I|` such products is cheap at `dist s t · bits I`.
* **(lower bound)** `TP L T p ⟹ d · log₂ (rank M_T) ≤ p`. Proof sketch: if `U` is supplied on
  `L.pow n` at price `P` by a network `W`, then for every region `R ⊆ Plane` separating `s`
  from `t`, `U` factors through the labels of the wires of `W` crossing `R`, so
  `rank (matOf n U) ≤ 2^(Σ_{i crossing R} bits (W.alphabet i))`; for `U = tpow T n` one has
  `matOf n U = M_T^{⊗ n}`; integrating the crossing bit size over the spheres of radius
  `r ∈ (0,d)` around `s` gives `W.cost ≥ d · n · log₂ (rank M_T)`. **[K]** for the
  two-letter alphabet at distance `1` (the cut factorization and the refutation of
  `TP posLayout gridT (1/2)` are kernel-checked); **[P]** in general.
* In particular **every** tensor on the wire layout is cheap at `w = d · bits A` **[K]**, and
  the wire indicator (rank `|A|`) has price exactly `w`.

Consequences for a single-wire instance: the direction condition at `w + d` is automatic, and
the base condition at `w − g` is exactly

```latex
\operatorname{rank} M_{E.\mathrm{act}(\sigma\circ a)}\ \le\ |A|\cdot 2^{-g/d}
\qquad\text{for every }\sigma .
```

### 5.5 The cheap locus is thin

For fixed `L` and `p`, the set `{T : X → ℂ | TP L T p}` is a Zariski-closed cone
(`TP.of_mem_zcl`, `TP.smul`, `TP.zero`). Hence, for any instance whose lifted target is not
cheap at `w − g`, the set `{a : I → ℂ | TP L (E.act a) (w − g)}` is Zariski closed with empty
Euclidean interior: if it contained a nonempty open set it would be the whole space and would
contain `Y`. So **no neighbourhood of a point is cheap**; the cheap atoms form a thin
algebraic set through `0`.

### 5.6 The grid obstruction

If `cheapBase` contains a product set `∏_{i ∈ I} S_i` with `|S_i| ≥ n + 1` for every `i`, and
`cheapDir ≠ ∅`, then no integral probe `f : (Fin n → I) → ℤ` of degree `n` can satisfy
`F(a) = 0` for all `a ∈ cheapBase` and `F(Y) ≠ 0` (the usual grid lemma: a multilinear form
of degree `n` in each coordinate that vanishes on a grid with `n+1` points per coordinate
vanishes identically). So the cheap base locus must be grid-free at the copy number used.

### 5.7 A claimed construction (to be verified)

**Padded wire, faithful lift.** Take the root-degree atom `a` on `I = Q ⊕ P ⊕ {1}` (§4).

* Sites `s ≠ t` with `d = dist s t ≤ 100`; alphabet `A` with `|A| ≥ (|Q| + 2)·2^(g/d)` and
  `|A| ≥ 2`; `L = Layout.wire s t A`; `X = A × A`; `w = d · bits A`.
* Inject `Q ⊔ {1}` into `A`. Define `row : A × A → I` and `sign ≡ 1` by
  * `row(x,x)` = the coordinate of `Q ⊔ {1}` assigned to `x`, and `row(x,x) = 1` (the unit
    index) on the remaining diagonal positions;
  * `row(x₁,x₂)` for `x₁ ≠ x₂` = a `P`-coordinate, cycling so that every `p ∈ P` is hit.
* Target: `Y(q) = 1`, `Y(1) = 1`, `Y(p) = 0`.

Then `E.act Y = wire A ℂ` (so `IsTarget L (E.act Y) w`), every tensor is cheap at `w` (so
`hexpensive` holds for any `h ≥ 0`), `row` is surjective, and for every embedding `σ`

```latex
E.\mathrm{act}(\sigma\circ a)=J+D,\qquad
D_{x,x}=
\begin{cases}
\sigma(a(q))-1, & x\ \text{is the position assigned to }q\in Q,\\
0, & \text{otherwise},
\end{cases}
```

where `J` is the all-ones matrix. Hence `rank ≤ |Q| + 1`, so by §5.4 the price is at most
`d·log₂(|Q|+1) ≤ w − g`, and the direction condition at `w + d` is automatic. The same
construction with `degree ≡ 0` works for the Laurent lift.

For the prime-power atom the construction is even simpler (it has many zero coordinates): take
`|A| ≥ |I_nonzero|·2^(g/d)`, put the coordinates with nonzero values on the diagonal (with
`Y = 1`), read one zero coordinate at the remaining diagonal positions (with `Y = 1`), and
read the other zero coordinates off the diagonal (with `Y = 0`), cycling so that `row` is
surjective; the lifted tensor is then a diagonal matrix with at most `|I_nonzero|` nonzero
entries, of price at most `d·log₂|I_nonzero| ≤ w − g`.

### 5.8 The cheap locus constrains the probe

In the construction of §5.7 (root-degree atom), `cheapBase` contains every integral atom `a'`
of house `≤ 2^B` with `a'(p) = 1` for all `p ∈ P` **and** `a'(1) = 1`: the lifted matrix is
then `J + diag(a'(q) − 1 for q ∈ Q, 0 elsewhere)`, of rank at most `|Q| + 1`. Order-zero
vanishing of the probe on this affine subspace forces, for every multiset `S` of `Q`
coordinates,

```latex
\sum_{\substack{i:\ \text{the }Q\text{-coordinates of }i\\\text{form the multiset }S}} f(i)=0 .
```

For a probe supported on the bridge words (one `Q` coordinate `q`, one `P` coordinate, units
elsewhere, value `f = M_{qp}`), the case `S = {q}` forces the row sums `Σ_p M_{qp}` to vanish
for every `q`.

In the prime-power variant of §5.7, `cheapBase` contains every integral atom `a'` of house
`≤ 2^B` that vanishes on all the zero coordinates of the atom (the lifted matrix is then
diagonal, with at most `|I_nonzero|` nonzero entries). Order-zero vanishing on this subspace
forces, for every multiset `S` of the remaining coordinates, the sum of `f(i)` over the words
whose multiset of remaining coordinates is `S` to vanish. In an encoding whose bridge words
use only those remaining coordinates, this forces the sum of `f` over the permutations of
each bridge word to vanish. So a lift that makes the atom cheap can be incompatible with a
bridge-supported probe; the cheap locus and the bridge support are not independent choices.

---

## 6. The questions

**Q1 — reductions and the non-degeneracy condition.** Verify or refute §5.1–§5.3, and state
the correct non-degeneracy condition under which the MA2 §4 question is non-vacuous. In
particular: is the constant-lift trivialization correct as stated? Is "the lift is faithful
(`row` surjective)" the right condition, or is a stronger one (e.g. a bound on the fibres of
`row`, or a requirement on the cheap locus) needed to make the question meaningful? Under any
natural hypothesis, does the direction condition at `w + d` become automatic?

**Q2 — the price on a network.** Prove or correct the single-wire price formula of §5.4, and
determine the price of a tensor on more general layouts:

* the general **cut-rank lower bound**: for an arbitrary wire network (with auxiliary sites
  anywhere in the plane) supplying a tensor on `L.pow n`, and an arbitrary region
  `R ⊆ Plane`, the tensor factors through the labels of the wires crossing `R`; state and
  prove the resulting lower bound for `TP L T p` in terms of the Schmidt ranks of `T` across
  spatial cuts, with the dependence on the geometry made explicit;
* the **chain case**: sites `s₀, …, s_m`, wires between consecutive sites. Is the price of a
  tensor `T` exactly `Σ_j dist(s_j,s_{j+1}) · log₂ (rank of T across the cut between s_j and
  s_{j+1})`?
* the best available **upper bounds**: which tensors on a general network are cheap at a
  price strictly below the target price `w`?

**Q3 — the padded construction.** Verify or refute §5.7. Does it give, for the prime-power
atom and for the root-degree atom, a faithful instance in which the base atom is cheap at
`w − g` in all conjugates and the direction atom is cheap at `w + d` in all conjugates? If it
is correct, give the explicit parameter choices (`d, g, h, B, θ, |A|`) compatible with all
hypotheses of `Multiplicity.lift` (including `Width L.supp 100`, the cardinality bounds and
the rate condition), and the exact price. If it is wrong, locate the flaw.

**Q4 — the cheap locus and the probe.** For a given instance, describe the cheap base locus
(the set of atoms whose lift is cheap at `w − g` in all conjugates) and what its size forces
on the probe `f`. In particular:

* does the construction of §5.7 really force the row sums of the incidence matrix to vanish
  (root-degree encoding), and the permutation sums of the bridge words to vanish (prime-power
  variant)? Derive the general constraint;
* formulate the compatibility condition between "the cheap locus contains the selected atom"
  and "the probe has the bridge support", and decide whether **any** instance can satisfy
  both. This is the question of whether the MA2 §4 target is compatible with the bridge
  obligation.

**Q5 — all conjugates.** Describe the Galois orbit of the prime-power atom (`χ ↦ χ^k`,
`k ∈ (ℤ/N)^×`) and of the root-degree atom (`q^{1/r} ↦ ζ_r^k q^{1/r}`), and determine which
price bounds are Galois-invariant (rank across cuts, purity, the number of distinct
coordinate values, …). Is there an instance in which one conjugate of an atom is cheap at
`w − g` and another is not? For the natural layouts, is the all-conjugates condition
automatic (for example because the Galois action permutes the character index)? For a Laurent
lift, does the condition at every `t ≠ 0` differ from the condition at `t = 1`?

**Q6 — what the application actually needs.** The probe vanishes at cheap atoms, while the
Goldbach readout is taken at the Goldbach point `a_G`; so the application needs a cheap atom
`a₀` close to `a_G` (`a_G = a₀ + e`, `‖e‖ ≤ exp(H − P)`), not a cheap `a_G` itself. State
precisely what is required of `a₀`:

* the cheapness of `a₀` is required in **all** conjugates, while the proximity is required at
  the chosen archimedean place; if `a₀` and `a_G` are both algebraic integers of house
  `≤ 2^B`, the product formula gives
  `‖e(i)‖ ≥ 2^(−(B+1)(d_K−1))` where `d_K` is the degree of the field generated by `e(i)`;
  what does this imply for the proximity `P` and for the budget
  `(θ' − θ)·P ≥ D + F + 4 + H`?
* the cheap locus is thin (§5.5) and must be grid-free (§5.6): can a cheap atom `a₀` exist
  within `exp(H − P)` of `a_G` for the `P` demanded by the budget?
* can any of these constraints be met simultaneously with the padded construction of §5.7?

---

## 7. What a satisfactory answer looks like

* A precise, correct statement of the price of a tensor on a single wire and on a chain, with
  proofs (Q2), and a general cut-rank lower bound for arbitrary wire networks.
* A verdict on the construction of §5.7: either a complete instance with explicit parameters
  and prices, or a precise refutation.
* A non-degeneracy condition under which the MA2 §4 obligation is meaningful, together with a
  construction of a faithful instance for the prime-power atom (or the root-degree atom), or a
  proof that no such instance exists under that condition.
* A precise description of the constraint that a given cheap base locus imposes on the probe,
  and a decision on whether cheapness of the selected atom is compatible with a
  bridge-supported probe.
* A treatment of the all-conjugates condition that is uniform in the Galois orbit, not a
  verification at the canonical embedding only.
* Statements that could be formalized in Lean 4 against the definitions of §1–§3 are a
  welcome bonus but not required.

---

## 8. Caveats

* **[K]** items were checked against exactly the definitions reproduced in §1–§3, in the
  library's own toolchain; **[P]** items are paper-level. In particular the upper bound of the
  single-wire price formula (§5.4) is kernel-checked for every alphabet and distance, while
  its lower bound is kernel-checked only for the two-letter alphabet at distance `1`; the
  general lower bound and the construction of §5.7 are not.
* The arithmetic atoms of §4 are formalized only for their integrality and house bounds; no
  price statement about them has been formalized.
* The framework's constants (`100`, `400`, `10^6`) are part of the statement of
  `Multiplicity.lift` as used here; they are not tuned for this application.
* `Multiplicity.lift` produces a probe `f` with no prescribed support. Whether a probe with
  the bridge support exists is a separate question (Q4); the price conditions of MA2 §4 are
  necessary for it, not sufficient.
