# ATG constructions — a tensor construction satisfying all five conditions

**How to read this file.** It is self-contained: no repository, code, or external reference is
available beyond what is written here. §2 reproduces, verbatim and with proofs omitted, the
definitions of the tensor-price framework in which the question is posed (a Lean 4 library,
written for toolchain `v4.34.1` and ported here to `v4.36.0`; the identifiers are the library's
own). §3 defines the arithmetic objects. §4 summarizes what has been established, with
kernel-checked items marked **[K]** and paper-level items marked **[P]**. §5 states the five
conditions precisely. §6 lists candidate escape routes. §7 states the request. §8 lists caveats.
The labels `MA…` name milestones of the project's log; every statement below is restated in full,
so nothing needs to be looked up.

---

## 0. What is being asked

The project studies the Type-II sum `rawTypeII N` (§1) and has tried to prove `rawTypeII N = o(N)`
by a transcendence mechanism: an integral probe that vanishes on a *cheap* locus of algebraic
objects and is nonzero on a *target*. The mechanism needs **five conditions at once**. Every
construction tried so far satisfies the first two and fails at one of the last three (§4.3).

The request is therefore:

> **Construct a tuple `(I, X, L, E, Y, w, h, g, d, B, θ, a, a₀, b, n, f, P)` satisfying all five
> conditions of §5, with explicit parameters and the exact constants; or prove that no such tuple
> exists; or identify which condition is the binding one and what minimal relaxation would make
> the other four compatible.**

The five conditions, in one line each. Two different atoms occur on the base side and must not be
conflated: `a` is the **bridge leg** (the atom whose readout is the bridge value) and `a₀` is the
**cheap base atom** that the assembler annihilates. The direction leg `b` is itself cheap.

1. **Atom.** `a, a₀, b : I → qbar` with algebraic-integer coordinates, house `≤ 2^B` in every
   embedding, `card I, card X ≤ 2^B`.
2. **Price.** `TP L (E.act (σ ∘ a₀)) (w − g)` and `TP L (E.act (σ ∘ b)) (w + d)` for every
   embedding `σ`, with a lift `E` that is injective with nonzero signs. The bridge leg `a` is
   not required to be cheap.
3. **Bridge.** An integral probe `f` with the bridge support and coefficients, nonzero on the
   target, that survives the order-2 test along the target direction, and whose readout at
   `(a, b)` is a nonzero multiple of `T^×(N)` — exactly, or as a limit of algebraic readouts.
4. **Cheap locus.** A cheap base locus small enough that no grid and no affine subspace forces
   the form to vanish at the target.
5. **Proximity and budget.** `‖a i − a₀ i‖ ≤ e^{H−P}` at the chosen embedding, with
   `P ≥ n(D+F+H) + (n−2)·log 2 + log(1/(ε·N·φ(N)))`. The stronger "gain budget"
   `P ≥ n(D+F+4+H)` is not imposed: it is refuted by MA16 (§4.1) and is not needed.

---

## 1. The target

Fix an even integer `N ≥ 4`, `U = ⌊N^{1/5}⌋`, and the truncated Möbius weight

```latex
a_m=\sum_{d\mid m,\ d>U}\mu(d)\in\mathbb Z .
```

The Type-II sum and its unit-restricted part are

```latex
\mathrm{rawTypeII}\,N=\sum_{\substack{m,n>U\\ 2mn<N}} a_m\,\Lambda(n)\,\Lambda(N-mn),
\qquad
T^{\times}(N)=\sum_{\substack{m,n>U,\ 2mn<N\\ (N-mn,N)=1}} a_m\,\Lambda(n)\,\Lambda(N-mn),
```

and `rawTypeII N = T^×(N) + R_N` with `R_N = O_η(N^η)`. The goal is `rawTypeII N = o(N)`.

Write `TPairs = {(m,n) : U < m, U < n, 2mn < N}` and `R = {s : N/2 < s < N}`. For a Dirichlet
character `χ` modulo `N`,

```latex
D_\chi=\sum_{(m,n)\in\mathrm{TPairs}} a_m\,\Lambda(n)\,\chi(mn),
\qquad
P_\chi=\sum_{s\in R}\Lambda(s)\,\chi(s),
\qquad
\sum_\chi\chi(-1)\,D_\chi\,\overline{P_\chi}=\varphi(N)\,T^{\times}(N).
```

**The bridge [K].** Take `I = Chars(N) ⊕ {1}`, `a(χ) = D_χ`, `b(χ) = conj P_χ`, `a(1) = 1`,
`b(1) = 0`, and let `f₀` be the sign probe (`f₀(i) = χ(−1)` on words with exactly two equal
character coordinates and units elsewhere, `0` otherwise). Then, for every `n ≥ 2`,

```latex
\mathrm{splitDot}\,f_0\,1\,a\,b
 \;=\; n(n-1)\sum_\chi\chi(-1)\,D_\chi\,\overline{P_\chi}
 \;=\; n(n-1)\,\varphi(N)\,T^{\times}(N).
```

This identity is kernel-checked. It is the only place where the arithmetic enters the framework:
the framework's output is a probe `f` with no prescribed support, and the application needs
`splitDot f 1 a b` to be a nonzero multiple of `T^×(N)`.

---

## 2. The tensor-price framework (definitions, verbatim)

### 2.1 Sites, layouts, tensors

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

A tensor on a layout `L : Layout S X` is a function `T : X → ℂ`; the sites are points of the
plane with the Euclidean distance.

### 2.2 Wire networks, exact supply, short supply, TP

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

In `L.pow n` all `n` copies of the layout live at the *same* sites.

### 2.3 Targets and the robust price obstruction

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

An `IsTarget` layout is, up to reindexing, a finite product of wires and triples in the plane,
the target tensor is the product of their indicators, and its nominal price is the sum of
`dist·bits` (wires) and `perim3·bits` (triples).

### 2.4 Atoms, lifts, and the assembler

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

`Multiplicity.assemblyStep` and `LaurentMultiplicity.assemblyStep` are proved in the library from
`[Arith.TransferLaws] [RobustPrice]`, and `RobustPrice` is in turn derived from `BlockObstruction`
(`RobustPrice.assemblyStep [BlockObstruction]`). Both `Arith.TransferLaws` and `BlockObstruction`
are discharged inside the library (`TransferLaws.assemblyStep`, `BlockObstruction.assembled`), so
the library also provides the hypothesis-free `Multiplicity.assembled : Multiplicity`, and
`Multiplicity.lift` is available without residual hypotheses.

**An instance** is a tuple `(I, X, L, E, Y, w, h, g, d, B, θ)` satisfying the hypotheses of
`Multiplicity.lift`. Its cheap loci are

```text
cheapBase = { a : I → qbar | Atom (fun T => TP L (E.act T)) B (w − g) a }
cheapDir  = { b : I → qbar | Atom (fun T => TP L (E.act T)) B (w + d) b }
```

### 2.5 Split powers, the probe, and the local estimate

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

/-- Symmetry of a tensor, i.e., invariance under permutations of the copies. -/
def IsSymmetric (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w

/-- Integral separator. The atom test `cheap` will typically be a TP upper bound. -/
structure Probe (I : Type) [Fintype I]
    (target : I → ℤ) (cheap : ∀ n : ℕ, ((Fin n → I) → ℂ) → Prop) (B H : ℝ) where
  n : ℕ
  pos : 0 < n
  f : (Fin n → I) → ℤ
  small (w : Fin n → I) : |(f w : ℝ)| ≤ (2 : ℝ) ^ (H * n)
  nonzero : f ⬝ᵥ (fun w => ∏ k, target (w k)) ≠ 0
  annihilate (x : (Fin n → I) → qbar)
      (sym : ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), x (w ∘ σ) = x w)
      (integral : ∀ w, IsIntegral ℤ (x w))
      (house : ∀ (σ : qbar →+* ℂ) w, ‖σ (x w)‖ ≤ (2 : ℝ) ^ (B * n))
      (cheaply : ∀ (σ : qbar →+* ℂ), cheap n (σ ∘ x)) :
    (fun w => (f w : qbar)) ⬝ᵥ x = 0

/-- The cheap-span test used by the probe (apart from symmetry). -/
def cheapTest (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ)
    (n : ℕ) (T : (Fin n → I) → ℂ) : Prop :=
  ∀ t, t ≠ 0 → TP (L.pow n) (E.power n t T) ((w - g/2)*n)
```

Here `E.power n t T x = t ^ (Σ_k E.degree (x k)) * (∏_k E.sign (x k)) * T (E.row ∘ x)` is the lift
applied letterwise. The two prices `w − g` and `w + d` enter through

```lean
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

The downstream consumer is the local estimate (natural-log scale; `D ≥ log(card I)`, `F` bounds the
coefficients of `f`, `H` bounds the coordinates). In the archimedean case the cost constant is
`c = 1` (the library's `ArchCost ℂ c` is `c = 1`, or `c = 0` in the ultrametric case):

```text
norm_splitDot_step :  0 < n, 0 ≤ P, card I ≤ exp D, |f w| ≤ exp (F·n), ‖a i‖, ‖b i‖ ≤ exp H,
                      hvan : 0 < P → ∀ t, PairVanishes f θ' (a − e) (b + t·e),
                      ‖e i‖ ≤ exp (H − P)
                      ⟹ ‖splitDot f j a b‖ ≤ exp((c(D+F+4) + H − (θ'−θ)P)·n)   for j ≤ θ·n
PairVanishes.far    :  0 < n, 0 ≤ P, card I ≤ exp D, |f w| ≤ exp (F·n), |Y i| ≤ exp H,
                      PairVanishes f θ a (Y − a), splitDot f 0 Y 0 ≠ 0, D+F+4+H < θ·P
                      ⟹ ¬ (∀ i, ‖Y i − a i‖ ≤ exp (H − P))
```

### 2.6 The calculus of TP (what is available)

All of the following are proved in the library for the definitions of §2.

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
TP.trace/send/move : … → TP L … (p + dist s t * bits Y)     (move data between sites)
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
TP.of_mem_zcl / isClosed_tp : the price sublevel {T | TP L T p} is Zariski closed and closed
ShortSupply.format : ShortSupply L T 0 (bits X) for every T
width_pair   : Width {a,b} (dist a b) ;  width_triangle, width_quad, width_polygon, exists_width
IsTarget.zero_or_one : every value of an IsTarget tensor is 0 or 1 ;  IsTarget.ne_zero
```

The rate condition `2·d·θ + 400·√θ ≤ g/2` with `g ≤ d` forces `θ < 1/4` and
`d ≥ 400√θ/(1/2 − 2θ)`. The width cap `100` applies to the geometric length, not to the
assembler's `d`; on a wire with `d = ℓ ≤ 100` the maximal rate is `((√5 − 2)/2)² ≈ 0.013932`, so a
first-derivative readout (`j = 1 ≤ θ·n`) needs `n ≥ 72`.

---

## 3. The arithmetic atoms

**Prime-power components (MA2 §3).** With `U` as in §1,

```latex
A_\chi(r)=\sum_{(m,n)\in\mathrm{TPairs},\ n=r} a_m\,\chi(mn),
\qquad
B_\chi(s)=
\begin{cases}
\chi(s), & s\in R,\\
0, & s\notin R ,
\end{cases}
```

so that `D_χ = Σ_r Λ(r) A_χ(r)` and `P_χ = Σ_s Λ(s) B_χ(s)` exactly. Every `A_χ(r)`, `B_χ(s)` and
`conj B_χ(s)` is an algebraic integer, and uniformly in `χ, r, s` and every embedding
`σ : qbar →+* ℂ` **[K]**:

```latex
\lVert\sigma(A_\chi(r))\rVert\ \le\ \sum_{m\le N}|a_m|\ \le\ \frac{N(N+1)}2,
\qquad
\lVert\sigma(B_\chi(s))\rVert\le 1 .
```

So `B = 2·log₂ N` bounds the house of the base atom and `B = 0` that of the direction atom. These
are the house halves of condition 1 only: condition 1 also asks for `100 ≤ B` and
`card I, card X ≤ 2^B`, so the working value is `B = max{100, ⌈log₂ max(card I, card X, N²)⌉}`.
In the **split format** with index `((m,n), d)`, `d | m`, `d > U`, and coordinate `μ(d)·χ(mn)`,
every coordinate has house at most `1`, and the coordinates sum to `A_χ(r)` **[K]**.

**Root-degree atom (MA4).** For `r ≥ 1`, on `I = Q ⊕ P ⊕ {1}`,

```latex
a_r(q)=q^{1/r}-1,\qquad a_r(p)=a_r(1)=1,\qquad
b_r(p)=p^{1/r}-1,\qquad b_r(q)=b_r(1)=0 ,
```

with house `log₂(N^{1/r}+1)` and conjugates `ζ_r^k q^{1/r} − 1`. Its bridge readout is
`splitDot f 1 a_r b_r = Σ_{q,p} f_{qp}(q^{1/r}−1)(p^{1/r}−1)` for `f` supported on the words with
exactly one `Q` and one `P` coordinate, and `T^× = lim_{r→∞} r²·splitDot f 1 a_r b_r`.

**Literal character atom.** `a(χ) = D_χ`, `b(χ) = conj P_χ` on `I = Chars(N) ⊕ {1}`. Its
coordinates contain `Λ(r) = log p`, which is transcendental; by Baker's theorem on linear forms in
logarithms the coordinates are algebraic only when they vanish, so the literal atom has **no
house at all** and is not an algebraic-integer atom.

**Galois action.** The coordinates of the prime-power atom lie in `ℚ(ζ_e)`, where `e` is the
exponent of `(ℤ/N)^×` (not necessarily `ℚ(ζ_N)`); the orbit is `χ ↦ χ^k`, `k ∈ (ℤ/e)^×`.

The framework needs both legs on one finite index set `I`; any finite `I` carrying both (for
instance `I = Chars(N) × {0,…,N} × {base, dir}`) is allowed.

---

## 4. What has been established

### 4.1 Kernel-checked

* **House bounds (MA2.1).** The prime-power, split and root-degree atoms satisfy the
  integrality-and-house half of condition 1. The cardinality half (`card I, card X ≤ 2^B`) and
  `100 ≤ B` are not part of the kernel-checked statement; they are imposed by taking `B` large
  enough.
* **The bridge (MA10).** `splitDot f₀ 1 a b = n(n−1)·φ(N)·T^×(N)` for the sign probe on the literal
  character atom.
* **Negative-price rigidity (MA11.2.9).** `TP L T p ∧ p < 0 ⟹ T = 0`; the zero atom is cheap at
  every price; with the identity lift the all-ones atom is cheap exactly at `0 ≤ p` (and
  `0 ≤ B`); the source hypotheses force `0 ≤ w` and `0 ≤ w + h` but not `0 ≤ w − g`, and a
  realizable instance with `w − g < 0` exists. The witness for the last clause is degenerate (a
  one-letter format at a single site, `θ = 0`), so it shows satisfiability, not a usable
  instance. This file was checked against the library in an external checkout under `v4.34.1`
  and is not built by the present project.
* **Constant-lift trivialization.** With the row constantly `i₀`, signs equal to the diagonal
  indicator and `Y ≡ 1`, the lifted target is the wire indicator, every input costs at most `w`,
  and any atom with `a(i₀) = 0` is cheap at every price in every conjugate. So condition 2 is
  vacuous without an injectivity requirement on the lift. Only the first clause (the lifted
  target is the wire indicator) is a file in this project; the other two were checked against
  the library's definitions in an external scratch file.
* **Grid obstruction (MA11-B1).** If the cheap base locus contains a product set `∏_{i∈I} S_i` with
  `|S_i| ≥ n+1` for every `i`, then any multilinear form of degree `n` in each coordinate that
  vanishes on it vanishes identically; hence no probe can vanish on the cheap locus and be nonzero
  at the target.
* **Wire price formula.** On `Layout.wire s t A` with `s ≠ t`, a product of a site-`s` and a
  site-`t` function is pure, and a sum of `|I|` such products costs `dist s t · bits I`; so every
  tensor on the wire layout costs at most `w = dist s t · bits A`. The matching lower bound
  `TP L T p ⟹ dist s t · log₂ rank(M_T) ≤ p` is paper-level in general; what is kernel-checked
  for the two-letter alphabet at distance `1` is the cut factorization of an exact supply
  together with one refutation (`¬ TP posLayout gridT (1/2)` for a full-rank `gridT`), not the
  general rank inequality. The upper-bound half was checked in an external scratch file.
* **Squeeze (MA2.2 A).** Under `card I ≤ e^D`, `|f i| ≤ e^{F n}`, `‖Y i‖ ≤ e^H`,
  `splitDot f 0 Y 0 ≠ 0`, `0 ≤ P`, `D+F+4+H < θ·P`, `θ ≤ 1/2` **and the closeness hypothesis
  `‖Y i − a i‖ ≤ e^{H−P}` for every `i`**, every coordinate satisfies
  `‖Y_i − a_i‖ < e^{−H}(card I)^{−2} e^{−2F−8} ≤ e^{−8} < 1/2`. The closeness hypothesis is
  essential: without it the statement is false. The vanishing hypothesis of `PairVanishes.far`
  is not used, so this is a budget remark — the closeness `e^{H−P}` with `P > 2(D+F+4+H)` is
  already `< 1/2` — and not a proximity bound deduced from a vanishing condition.
* **Character-direction proximity no-go (MA2.2 B).** The exact direction coordinate
  `conj B_χ(s) = conj χ(s)` is a root of unity at every admissible unit index, so its norm is `1`.
  The squeeze forces every coordinate of the direction leg `Y − a` of a `PairVanishes.far` package
  to have norm `< 1/2`, so no such package can host that raw direction leg.
* **Character-model perturbation-family no-go (MA15).** In the model `I = Chars ⊕ {u}`,
  `a(u) = 1`, `b(u) = 0`, take the prescribed sign probe (with one free value on the all-`u`
  word); the full perturbation-family vanishing at `θ'` then forces one of: `e(u) = 1` (which
  gives `P ≤ H`, so the framework's estimate is vacuous); `e(u) ≠ 1` with order `1` (the readout
  is exactly the linear form `n(n−1)Σ_χ χ(−1) ε(χ) conj P_χ`, so the hypothesis already implies
  the desired estimate through a triangle inequality, and `norm_splitDot_step` is strictly
  weaker); or order `≥ 2` (the readout vanishes). The kernel-checked part is this trichotomy for
  `θ'·n ≥ 1`, which is also the range in which the three cases are exhaustive. The rigidity step —
  that *every* probe carrying the bridge as an identity in the data has the prescribed form — is
  paper-level (a symbolic check).
* **Probe-compatibility package is empty (MA16).** For any functional `f`, the readout at `(a, b)`
  differs from the readout at the cheap pair `(a−e, b)` by at most
  `|splitDot f 1 a b − splitDot f 1 (a−e) b| ≤ n(n−1)·2^{n−2}·e^{n(D+F+H)−P}`, and the assembler's
  own vanishing kills the second term; hence with the bridge `|T^×(N)| ≤
  2^{n−2} e^{n(D+F+H)−P}/φ(N)`. With the gain budget `P ≥ n(D+F+4+H)` this gives
  `|T^×(20)| ≤ e^{−8}/φ(20)`, while `T^×(20) = −log 3·log 11 < −2`: no functional is at once the
  assembler's probe and bridge-carrying. The same failure holds at every tested `N` (this last
  clause is a numerical check, not a kernel-checked statement).

### 4.2 Paper-level

* **Conjugation invariance (MA17 §4).** For every field automorphism `τ` of `ℂ`,
  `TP(L,T,p) ⟺ TP(L,τT,p)`: apply `τ` to the local kernels of a supply witness; the wire entries
  are `0` and `1`, the costs and budgets are real and unchanged. Hence **one embedding suffices for
  the price**, and purity, every flattening rank, tensor rank, zeros and the number of distinct
  coordinate values are invariant. Only absolute values (the house bound) need a separate check.
* **Injectivity criterion (MA17 §2).** The lift recovers the atom exactly when for each raw letter
  `i` there is a position `x` with `row(x) = i` and `|sign(x)| = 1`. Surjectivity of `row` alone
  overlooks zero signs, which erase the corresponding basis vector.
* **Wire price formula, general case (MA17 §2).** `π(M) = ℓ·log₂ rank(M)` for a nonzero matrix `M`
  on a wire of length `ℓ`; the lower bound is the cut-factorization argument (a supplied tensor
  factors through the labels of the wires crossing any region, and the distance function is
  1-Lipschitz). On a straight chain the least cost of a single exact supply is
  `C(U) = Σ_j ℓ_j log₂ r_{S_j}(U)`, and the general cut bound is
  `π_L(T) ≥ max_S δ_S log₂ r_S(T)`.
* **Padded injective lifts (MA17 §3).** With sites `(0,0)` and `(100,0)`, an alphabet of size `m`,
  all signs `+1`, and `ℓ = d = g = h = 100`, `θ = 1/100`, `w = 100·log₂ m`,
  `B = max{100, ⌈log₂ max(m², |I|, N²)⌉}`, both natural atoms satisfy condition 2 with injective
  lifts. The lifted base atom is cheap, so it is a candidate for `a₀` but not for the bridge leg
  `a`:
  * root-degree, `m = max{2(|Q|+2), |P|+1}`, each `q` once on the diagonal, the unit `u` on the
    remaining diagonal positions, each `p ∈ P` at one off-diagonal position and one fixed
    `p₀ ∈ P` at all remaining off-diagonal positions (so that every letter of `I` is read and
    the lift is injective), `Y_Q = Y_u = 1`, `Y_P = 0`:
    the lifted base is `J + diag(δ)` with `δ_q = σ(q^{1/r}) − 2`, of rank
    `1 + #{q ∈ Q : q ≠ 2^r}`, price `100·log₂(1 + #{q ≠ 2^r}) ≤ w − g`; the lifted direction has
    rank `m`, price `w`;
  * prime-power, `m = max{2, 2k, |I|+1}` with `k = |supp a|`: the lifted base is diagonal with `k`
    nonzero entries (price `100·log₂ k ≤ w − g`) and the lifted direction is a weighted partial
    permutation of rank `l = |supp b|` (price `100·log₂ l ≤ w`).
* **Order-2 obstruction (MA17 §5).** In any entry-lift instance, let `a₀` be a cheap base with
  `a₀_u ≠ 0` and let the probe's support be the bridge words (one `Q` letter, one `P` letter,
  `n − 2` copies of the filler `u`). The target `Y`, with its unread coordinates replaced by roots
  of unity, is an integral atom of house at most `max(1, ‖Y‖)` whose lift is the lifted target,
  hence a cheap direction at `w ≤ w + d`. Writing `F(z) = u^{n−2}R(z)` with `R` homogeneous
  quadratic,

  ```latex
  F(a_0+tY)=(a_{0,u}+tY_u)^{n-2}\bigl(R(a_0)+t\,D_YR(a_0)+t^2R(Y)\bigr),
  ```

  so vanishing through order `2` gives `R(a₀) = 0`, `D_YR(a₀) = 0`, `R(Y) = 0`, hence `F(Y) = 0`,
  contradicting `splitDot f 0 Y Y ≠ 0`. In the padded instances the `j = 2` split power is itself
  cheap at `n(w − g/2)`, so the `Probe` interface tests orders `0`, `1`, `2` even when `θn = 1`.
  For `r ≥ 2` and distinct prime labels, order `1` already suffices at the root-degree base.
* **Cheap locus of the padded families (MA17 §5).** The root padding's cheap base locus contains
  every integral atom with `a'(p) = a'(u)` for all `p ∈ P` (in particular `a'(p) = a'(u) = 1`)
  and `a'(q)` arbitrary; order-zero vanishing then forces `M·1 = 0` for a bridge-supported probe,
  and order `≥ 1` forces `M = 0`. Independently, the padded target has `Y_P = 0`, so `F(Y) = 0`
  for every bridge-supported probe even at order zero.
* **Proximity bounds (MA17 §6).** If `a₀` and `a` are both integral of house at most `2^B` and
  `e = a − a₀ ≠ 0`, then for each nonzero coordinate difference, with `d_i = [ℚ(e_i) : ℚ]`,

  ```latex
  2^{-(B+1)(d_i-1)}\ \le\ |e_i|\ \le\ e^{H-P},
  \qquad
  P\ \le\ H+(B+1)(d_i-1)\ln 2 .
  ```

  At a fixed point `a ∉ V_{w−g}`, on the padded wire with `M_G = E a` and `R = ⌊m/2⌋`,
  `s_{R+1}(M_G) ≤ ‖M_G − E a₀‖_Frob ≤ m e^{H−P}`, so a positive `s_{R+1}` forces
  `P ≤ H + ln(m/s_{R+1})`. Moving points show that thinness of the cheap locus alone gives no
  uniform separation.

### 4.3 The constructions tried, and where each fails

| construction | atom (1) | price (2) | bridge (3) | cheap locus (4) | proximity (5) |
|---|---|---|---|---|---|
| literal character atom `D_χ`, `conj P_χ` | fails (logs, no house) | — | bridge verified, but only for the literal atom | — | — |
| prime-power atom `A_χ(r)`, `conj B_χ(s)` | verified | padded lift works | polarization node dead (Baker, cond. 3(ii)) | padded locus too large | direction leg has norm `1` |
| split (signed divisor) format | verified | not attempted | — | — | — |
| root-degree atom `q^{1/r} − 1` | verified | padded lift works | order-2 obstruction; limiting bridge refuted (cond. 3(iii)) | padded locus too large | squeeze and selected-place no-go |
| explicit product candidate | — | — | integrality fails | — | fixed-`N` budget leaves no gain |
| constant / padded lifts | — | vacuous or degenerate | target has `Y_P = 0` | affine subspaces | — |
| geometric-grid / box atoms | verified | wire containment refuted | — | grid obstruction | — |
| reduced-locus single-pair probe | — | — | local fragment verified | prescribed locus | Goldbach application open |

In column (2) the price is the price of the cheap base atom `a₀`; the padded lifts make the natural
base atoms cheap, so those atoms cannot serve as the bridge leg `a` of column (3).

---

## 5. The five conditions, precisely

Throughout, `I` and `X` are finite types, `L : Layout Plane X`, `E : EntryLift I X` (or a
`LaurentLift`), `Y : I → ℤ`, and `w, h, g, d, B, θ` satisfy the hypotheses of
`Multiplicity.lift` (§2.4). Write `H = B·log 2` for the natural-log house.

Three atoms occur: the **bridge leg** `a`, the **cheap base atom** `a₀`, and the **direction
leg** `b`. The bridge leg and the cheap base atom are different objects. The assembler
annihilates every cheap pair, so a bridge leg that were itself cheap would have
`splitDot f 1 a b = 0` and could not carry the bridge; the price condition of condition 2 is
therefore imposed on `a₀`, not on `a`.

### Condition 1 — Atom

`a, a₀, b : I → qbar` satisfy

```text
IsIntegral ℤ (a i),  IsIntegral ℤ (a₀ i),  IsIntegral ℤ (b i)   for every i ∈ I
‖σ (a i)‖ ≤ 2^B,  ‖σ (a₀ i)‖ ≤ 2^B,  ‖σ (b i)‖ ≤ 2^B             for every σ : qbar →+* ℂ and i ∈ I
card I ≤ 2^B,  card X ≤ 2^B,  100 ≤ B
```

*Status:* the integrality-and-house half is achieved by the prime-power atom (`B = 2·log₂ N`), the
split format (`B = 0`) and the root-degree atom (`B = log₂(N^{1/r}+1)`); the cardinality half and
`100 ≤ B` are imposed by taking `B = max{100, ⌈log₂ max(card I, card X, N²)⌉}`.

### Condition 2 — Price

```text
TP L (E.act (σ ∘ a₀)) (w − g)      for every σ : qbar →+* ℂ
TP L (E.act (σ ∘ b))  (w + d)      for every σ : qbar →+* ℂ
```

and, for a Laurent lift, the same at every nonzero evaluation parameter `t`. The lift must be
**injective with nonzero signs**: for each `i ∈ I` there is `x ∈ X` with `E.row x = i` and
`|E.sign x| = 1`. The bridge leg `a` is not required to be cheap.

*Status:* achievable for the natural atoms by the padded constructions of §4.2. One embedding
suffices. On a wire of length `ℓ` the condition is the rank condition
`rank ≤ 2^{(w−g)/ℓ}` on the lifted matrix. Without the injectivity requirement the condition is
vacuous (constant lift). The padded lifts make the natural base atoms cheap, so those atoms can
serve as `a₀` but not as the bridge leg `a`; producing a bridge leg that is close to the cheap
locus without lying in it is the content of conditions 4 and 5.

### Condition 3 — Bridge

There are `n ≥ 2` and an integral probe `f : (Fin n → I) → ℤ` with

```text
splitDot f 0 Y Y ≠ 0
splitDot f 1 a b = c · n(n−1) · φ(N) · T^×(N)        with c ≠ 0, c ∈ qbar
```

(or the limiting form described in (ii) below), and `f` annihilates the cheap pairs to the order
supplied by the assembler; in particular `splitDot f 1 a₀ b = 0` whenever `1 ≤ θ·n`. Since the
target direction `Y'` (the target with unread coordinates replaced by roots of unity) is a cheap
direction, `f` must also satisfy `splitDot f j a₀ Y' = 0` for `j = 0, 1, 2` whenever the `j`-th
split power is cheap at `n(w − g/2)`.

*Known obstructions.*

(i) *Order 2.* With the bridge support (one `Q`, one `P`, `n − 2` fillers `u`) and a cheap base
with `a₀_u ≠ 0`, the order-2 vanishing along `Y'` forces `splitDot f 0 Y Y = 0`. A zero filler
removes the obstruction but makes the first-derivative readout at the cheap base vanish to order
`n − 2`. The only padding-free alternative for a bilinear readout is `n = 2`, which the current
assembler's degree-one eligibility excludes.

(ii) *Algebraicity.* For algebraic-integer atoms `a, b` and integral `f`, `splitDot f 1 a b` is an
algebraic integer, so an exact identity with `c ∈ qbar` forces `T^×(N) ∈ qbar`. But `T^×(N)` is a
quadratic form in logarithms of primes; its transcendence is not known in general, and in the
polarized form — where the readout is a linear form in logarithms, as in
`D_χ = Σ_r Λ(r)·A_χ(r)` — Baker's theorem already rules the identity out unless that form
vanishes. This is the "polarization node dead" entry of §4.3. The kernel-checked bridge of §1 uses
the literal atom, whose coordinates are transcendental, and therefore does not satisfy condition 1.
A bridge for algebraic atoms must consequently be a *limit* of algebraic readouts, as in the
root-degree atom, `T^×(N) = lim_{r→∞} r²·splitDot f 1 a_r b_r`.

(iii) *Limiting bridges.* The limiting form is itself constrained by the assembler's estimate
(§2.5, `norm_splitDot_step`): the readout at *any* atom within `e^{H−P}` of a cheap base is at most
`exp((c(D+F+4) + H − (θ'−θ)P)·n)`, where `θ'` is the vanishing order supplied by the instance and
`θ < θ'` the readout order (with `1 ≤ θ·n`). A limiting bridge
`T^×(N) = lim_{r→∞} r²·splitDot f 1 a_r b_r` therefore requires the bridge legs `a_r` to approach
their cheap bases slowly enough that `r²` times this bound does not vanish. For a root-degree
family the natural rate is `‖a_r − a₀‖ ≍ (log N)/r`, already for the cheap base
`a₀ = (0 on Q, 1 on P ∪ {u})` of the padded construction, that is
`P_r = H + log r − log log N + O(1)`, and then the estimate gives

```text
r²·|splitDot f 1 a_r b_r| ≤ r^{2−(θ'−θ)n}·e^{O(n)} → 0   as soon as (θ'−θ)·n > 2,
```

so such a family cannot carry a nonzero limit. The perturbation-family vanishing
`PairVanishes f θ' a₀ (b_r + t·(a_r − a₀))` for all `t` is available in the padded wire instance:
every atom of house at most `2^B` is a cheap direction there (the bound `w + d` corresponds to
rank `≤ 2m`), and `t ↦ splitDot f j a₀ (b + t·e)` is a polynomial of degree at most `j`, so
`θ'·n + 1` integer values of `t` suffice. Note that in the padded construction the atoms `a_r` are
themselves cheap, so they are not bridge legs at all (see the status of condition 2); this
obstruction is what would remain if a lift were found in which they are not cheap.

### Condition 4 — Cheap locus

The cheap base locus `A` used by the assembler (for `Multiplicity.assemblyStep`:
`A = {a' | Atom (fun T => TP L (E.act T)) B (w − g) a'}`; for a specialized assembler: the
prescribed family) must admit a probe, i.e. it must not force

```text
F(a') = splitDot f 0 a' b' = 0   for all cheap a', b'   together with   F(Y) ≠ 0
```

to be contradictory. It must contain `a₀` and must not contain the bridge leg `a`. Two known
obstructions: a product grid of side `n + 1` in every coordinate forces `F ≡ 0`; an affine
subspace through the atom (as in the padded families) forces `M·1 = 0`, and at order `≥ 1` forces
`M = 0`.

*Status:* not achieved by any construction on the list. The padded lifts satisfy condition 2
exactly by making the cheap locus large.

### Condition 5 — Proximity and budget

There is a cheap atom `a₀` with

```text
‖a i − a₀ i‖ ≤ e^{H−P}     at the chosen embedding, for every i ∈ I
P ≥ n(D+F+H) + (n−2)·log 2 + log(1/(ε·N·φ(N)))      (the direct estimate, MA16-A)
```

The first inequality is what makes `|T^×(N)| ≤ ε·N` follow from the assembler's own vanishing: the
probe kills `splitDot f 1 a₀ b`, and the readout at `(a, b)` differs from the one at `(a₀, b)` by
at most `n(n−1)·2^{n−2}·e^{n(D+F+H)−P}`. The simplified form
`P ≥ n(D+F+H) + log(1/(ε φ(N)))` omits the two lower-order terms `(n−2)·log 2` and
`log(1/N)`, so it is weaker than the exact requirement.

The stronger "gain budget" `P ≥ n(D+F+4+H)` is **not** imposed. It is the budget of the local
estimate with `θ' − θ = 1/n`, and by MA16 (§4.1) it forces `|T^×(N)| ≤ e^{−8}/φ(N)`, which is
false at `N = 20` and at every tested `N`; it is also unnecessary, since the direct estimate above
already gives `|T^×(N)| ≤ ε·N`.

*Known constraints:* the squeeze of §4.1 (with its closeness hypothesis) forces every coordinate of
`a₀` to lie within `e^{−8}(card I)^{−2}` of the corresponding coordinate of `a` once
`P > 2(D+F+4+H)` — for an atom whose coordinates are `0/±1`, within that distance of `0/±1`; the
product formula bounds `P` by the degree of the field generated by the error; the character-model
package with the gain budget is refuted at `N = 20` and at every tested `N`.

---

## 6. Candidate escape routes (not solutions)

These are the directions the project's own no-gos leave open. None is known to work. Any route
must also respect the two obstructions added in §5, condition 3: an exact bridge identity for
algebraic atoms forces `T^×(N) ∈ qbar`, and a limiting bridge must approach its cheap base slowly
enough that `r²` times the assembler's estimate does not vanish.

* **E1 — a bridge support with no filler coordinate.** The order-2 obstruction needs `n − 2`
  padding coordinates. A bilinear readout of `Σ M_qp α_q β_p` by a degree-one split power forces
  them, so this route needs a different readout mechanism (a different split-power degree, a
  polarization, or a contraction). A polarization that turns the readout into a linear form in
  logarithms is ruled out by §5, condition 3(ii).
* **E2 — two padding coordinates with a bridge-neutral correction.** A correction such as
  `(x_{u₁} − x_{u₂})·G` is invisible at the atom but active on the perturbation family; its cost is
  coefficient height proportional to the inverse perturbation size.
* **E3 — a specialized assembler with a prescribed cheap family.** The cheap locus is then thin by
  construction, so condition 4 is automatic. The probe's bridge support must be prescribed too, and
  condition 5 becomes the entire content.
* **E4 — a thin cheap locus on a padded wire.** The lift's image is a linear subspace of the
  matrix space; the cheap locus is its intersection with the determinantal variety
  `{rank ≤ 2^{(w−g)/ℓ}}`. For it to be thin while containing the atom, the atom's values must admit
  a low-rank arrangement under the target's constraint (diagonal positions read coordinates with
  `Y ≠ 0`, off-diagonal positions coordinates with `Y = 0`). No known atom has this property.
* **E5 — a zero filler at the cheap base, nonzero at the bridge leg.** The readout then carries the
  factor `(e_u)^{n−2}`, so the proximity bound on `e_u` controls the readout directly. Since
  `e_u = a_u − a₀_u = a_u` here, the proximity also forces `|a_u| ≤ e^{H−P}`: with a filler value
  of size `1` on the bridge leg this gives `P ≤ H`, so the route needs a bridge leg whose filler
  coordinate is itself exponentially small.

---

## 7. The request

**Construct a tuple `(I, X, L, E, Y, w, h, g, d, B, θ, a, a₀, b, n, f, P)` satisfying conditions
1–5 of §5**, with

* explicit types, layout, lift and target, and all parameters satisfying the hypotheses of
  `Multiplicity.lift` (or of the specialized assembler the construction uses);
* the exact prices, proved from the definitions of §2 (a rank computation on a wire, a sum of pure
  tensors, or a network construction);
* the probe `f` with its support and coefficients, the order-`2` check along the target direction
  carried out explicitly, and the bridge readout at `(a, b)` verified — exactly, or as a limit of
  algebraic readouts — with the obstructions of §5, condition 3 (i)–(iii) checked;
* the cheap base locus described concretely, with the grid and affine-subspace obstructions
  checked, and with `a₀` in it and the bridge leg `a` outside it;
* the proximity and the budget with explicit constants, at least for one `N`.

As originally phrased — with the cheap base atom and the bridge leg identified, and with the gain
budget — this request has no solution: see §4.1 (MA16) and §5, condition 3. The conditions above
are the corrected form.

Alternatively:

* **prove that no such tuple exists**, with a precise impossibility statement (for example: for
  every instance satisfying conditions 1–2 with an injective lift, the cheap base locus contains an
  affine subspace through the atom, or the order-2 test is unavoidable);
* or **identify the binding condition** and the minimal relaxation under which the other four
  become compatible.

Partial answers are useful if they are precise about what remains: for example, a construction
satisfying conditions 1, 2 and 4 with a bridge that survives the order-2 test, or a proof that
condition 3 alone is impossible for any degree-one split-power readout of a bilinear form.

---

## 8. Caveats

* Items marked **[K]** were checked against exactly the definitions reproduced in §2, in the
  library's own toolchain; items marked **[P]** are paper-level. The padded constructions, the
  conjugation invariance, the order-2 obstruction and the proximity bounds are paper-level, and so
  are the two obstructions added in §5, condition 3 (algebraicity, limiting bridges). Where a
  **[K]** item was checked only in an external checkout under `v4.34.1` or in a scratch file
  outside the project, §4.1 says so.
* The library's source tree contains no `sorry` and no `axiom`, and it provides the hypothesis-free
  `Multiplicity.assembled : Multiplicity`; the typeclass hypotheses quoted in §2.4 are discharged
  inside the library.
* The framework's constants (`100`, `400`, `10^6`) are part of the statement of
  `Multiplicity.lift` as used here; they are not tuned for this application.
* `Multiplicity.lift` produces a probe with no prescribed support. Whether a probe with the bridge
  support exists is the content of condition 3; the price conditions are necessary for it, not
  sufficient.
* The local estimate of §2.5 needs the perturbation-family vanishing
  `PairVanishes f θ' a₀ (b + t·(a − a₀))` for every `t`, which is not one of the five conditions;
  §5, condition 3(iii) records where it is available.
* A statement that could be formalized in Lean 4 against the definitions of §2 is a welcome bonus,
  but not required.
