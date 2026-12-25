# Problem B — the unit-restricted Type-II sum is `o(N)`

**Self-contained mathematical statement. No external files are referenced; everything below is
mathematics, and every input is either proved here in outline or stated as an explicit hypothesis.**

---

## 0. What is asked

For even `N` put

```latex
U=\lfloor N^{1/5}\rfloor,\qquad
a_U(m)=\sum_{\substack{d\mid m\\ d>U}}\mu(d),
```

and let `Λ` be the von Mangoldt function. Define the **unit-restricted Type-II sum**

```latex
T^\times(N)=\sum_{\substack{m,n>U\\ 2mn<N\\ (N-mn,N)=1}}
a_U(m)\,\Lambda(n)\,\Lambda(N-mn).
```

> **Problem (B).** Prove that for every `ε > 0` there is `N₀` such that
> `|T^×(N)| ≤ ε·N` for every even `N ≥ N₀`.

Three outcomes are acceptable, in decreasing strength:

* **(S1)** a proof of (B);
* **(S2)** a theorem of the form "if `H`, then (B)", where `H` is a precisely stated hypothesis
  that is strictly weaker than (B) and is not a reformulation of it;
* **(S3)** a proof that the framework of §3 cannot prove (B) as posed, or an extension of the
  no-go of §4.3 to a strictly larger class of arguments.

Partial results are welcome when labelled as such. A complete proof must carry all constants;
"standard" estimates must be stated and proved, or cited precisely. Numerical evidence must be
labelled as evidence, never as proof.

---

## 1. Why (B) is the whole remaining problem

The classical Type-II sum is

```latex
T_{\mathrm{II}}(N)=
\sum_{\substack{m,n>U\\ 2mn<N}} a_U(m)\,\Lambda(n)\,\Lambda(N-mn)
\;=\;T^\times(N)+R_N ,
```

where `R_N` is the part with `(N−mn, N) > 1`. That part is already controlled:

> **Known (proved, with constants).** Let `Λ_w(p^k) = w_p` for `k ≥ 1` and `Λ_w = 0` elsewhere,
> with `0 < w_p ≤ log p`, and let `R_w(N)` be the corresponding non-unit sum, for **any**
> integral cutoff `U ≥ 0`. Then for every `N ≥ 2`
>
> ```latex
> |R_w(N)|\;\le\;\sqrt{N/3}\,(\log N)^2 ,
> \qquad\text{hence}\qquad
> |R_w(N)|\le \varepsilon N
> \quad\text{for}\quad
> N\ge \max\Bigl\{2,\ \Bigl(\frac{64}{\sqrt3\,e^2\varepsilon}\Bigr)^4\Bigr\},
> ```
>
> and `|R_w(N)| = O_η(N^η)` for every `η > 0`. In particular `|R_N| = o(N)`.

*Proof sketch.* If `s = N − mn` contributes, then `Λ_w(s) ≠ 0` and `(s,N) > 1`, so `s = p^j`
with `p | N` and `N/2 < s < N`; two powers of one prime differ by a factor at least `2`, so each
`p | N` occurs at most once. With `k = N − s` (so `1 ≤ k < N/2`),

```latex
\left|\sum_{\substack{mn=k\\ m,n>U}} a_U(m)\,\Lambda_w(n)\right|
\;\le\;\frac{2^{\omega(k)}}{2}\sum_{n\mid k}\Lambda(n)
\;=\;\frac{2^{\omega(k)}}{2}\,\log k ,
```

because for `m > 1` the squarefree divisors of `m` split equally between the two signs of `μ`
(pair `d` with `d·q` for a fixed prime `q | m`), so the sum over any subset has absolute value at
most `2^{ω(m)−1} ≤ 2^{ω(k)−1}`; the case `m = 1` occurs only for `U = 0` and is covered by
`Λ_w(k) ≤ log k ≤ (2^{ω(k)}/2) log k`. Finally
`2^{ω(k)} ≤ C_b k^b` with `C_b = Π_{q < 2^{1/b}, q prime} 2q^{−b}`; take `b = 1/2`
(`C_{1/2} = 4/√6`) and `ω(N) ≤ log N` for `N ≥ 7` (the cases `N ≤ 6` are direct).

Consequently `T_II(N) = o(N)` along even `N` is **equivalent** to (B). Nothing else is missing
from the classical Type-II estimate.

---

## 2. Exact identities for `T^×`

Let `χ` run over the complex Dirichlet characters modulo `N`, and put

```latex
D_\chi=\sum_{\substack{m,n>U\\ 2mn<N}} a_U(m)\,\Lambda(n)\,\chi(mn),
\qquad
P_\chi=\sum_{N/2<s<N}\Lambda(s)\,\chi(s).
```

> **Identity 1 (character form).** For `N > 1`,
>
> ```latex
> \sum_{\chi \bmod N}\chi(-1)\,D_\chi\,\overline{P_\chi}
> \;=\;\varphi(N)\,T^\times(N).
> ```

*Proof.* Expand both sums. Since `conj(χ(s)) = χ(s^{-1})`, the inner character sum is
`Σ_χ χ(−mn·s^{-1})`, which by orthogonality equals `φ(N)` when `s ≡ −mn (mod N)` and `s` is a
unit, and `0` otherwise. The ranges `2mn < N` and `N/2 < s < N` force `s + mn = N`. ∎

> **Identity 2 (first-derivative / split-power form).** Let `I_N = Chars(N) ⊔ {1}` and
> `a(χ) = D_χ`, `b(χ) = conj P_χ`, `a(1) = 1`, `b(1) = 0`. For `n ≥ 2` let
> `f_n : I_N^n → ℤ` be `χ(−1)` on the tuples with exactly two coordinates equal to the same
> character and all other coordinates equal to `1`, and `0` elsewhere. With
>
> ```latex
> \operatorname{splitDot}(f,j,a,b)
> =\sum_{i\in I_N^n} f(i)\,[t^j]\prod_{k=1}^{n}\bigl(a(i_k)+t\,b(i_k)\bigr),
> ```
>
> one has, for every `n ≥ 2` and every `N > 1`,
>
> ```latex
> \operatorname{splitDot}(f_n,1,a,b)
> \;=\;n(n-1)\sum_{\chi}\chi(-1)\,a(\chi)\,b(\chi)
> \;=\;n(n-1)\,\varphi(N)\,T^\times(N).
> ```

*Proof.* On a support tuple the first split power is `a(χ)b(χ) + b(χ)a(χ) = 2a(χ)b(χ)`, and
there are `C(n,2)` such tuples, with `n(n−1) = 2·C(n,2)`; the second equality is Identity 1. ∎

> **Identity 3 (the full sum cannot replace `T^×`).** The same statement with `T_II(N)` in
> place of `T^×(N)` is false: at `N = 12` one has `U = 1`, `T^×(12) = 0`,
> `R_12 = −(log 2)²` and `T_II(12) = −(log 2)²`, so
> `splitDot(f_n, 1, a, b) ≠ n(n−1)·φ(12)·T_II(12)` for every `n ≥ 2`.

For orientation only (evidence, not proof):

| `N` | `T_II(N)` | `T^×(N)` | `R_N` |
|---|---|---|---|
| 12 | −0.480453 | 0 | −0.480453 |
| 100 | −52.972617 | −52.492164 | −0.480453 |
| 2000 | −1436.270971 | −1435.790518 | −0.480453 |
| 20000 | −13614.205442 | −13618.905570 | 4.700128 |
| 50000 | −45038.878779 | −45038.878779 | 0.000000 |

Also useful: `T^×(20) = −log 3 · log 11`, so `|T^×(20)| ≈ 2.634`.

---

## 3. The framework: prices, sectors, pressure

The proposed route to (B) is a "sector pressure" calculus. It is described here in full, because
the calculus is what a solution must either use or refute.

### 3.1 Sites, views, purity

A **view** on a finite set `X` is a family of equivalence relations `(≈_s)_{s ∈ ℝ²}` on `X` such
that only finitely many sites `s` carry information (i.e. `≈_s` is not the total relation for
only finitely many `s`). Write `V ≤ W` when `W` identifies at least as much as `V`
(`x ≈_s y` in `W` implies `x ≈_s y` in `V`); `⊥` is the view with no information.

* `atom_s` is the view with equality at `s` and no information elsewhere;
* `center(V) = V ⊔ atom_0` (the finest of the two at each site);
* `V ⊗ W` on `X × Y`: `(x,y) ≈_s (x',y')` iff `x ≈_s x'` in `V` and `y ≈_s y'` in `W`; `V^n` is
  the coordinatewise power; views pull back along maps.

A function `f : X → K` is **readable at `s`** if it is constant on the `≈_s`-classes. A tensor
`T : X → K` is **pure over `V`** if

```latex
T(x)=c\prod_{s\in S} f_s(x)
```

for a finite set of sites `S` and functions `f_s` readable at `s`. A view **separates** `X` if
`x ≈_s y` for all `s` implies `x = y`.

### 3.2 Prices

Let `K` be a field with a **nonarchimedean** absolute value `v`. A **plane price** assigns to
every view `V` on a finite set `X` and every tensor `T : X → K` a value
`val(V, T) ∈ ℝ ∪ {−∞}` (write `log 0 := −∞`), with:

1. **(zero)** `val(V, T) = −∞ ⟺ T = 0`;
2. **(tensor product)** `val(V ⊗ W, T ⊗ U) = val(V,T) + val(W,U)`;
3. **(scaling)** `val(V, c·T) = log v(c) + val(V,T)`;
4. **(integral pure kernels)** if `f : X × Y → K` is pure over `V ⊗ W`, `v(f(x,y)) ≤ 1` for all
   `(x,y)`, and `U(y) = Σ_x T(x) f(x,y)`, then `val(W, U) ≤ val(V, T)`;
5. **(direct sums)** if `S` is a finite nonempty set of sites containing all informative sites of
   `V`, and the tensors `T_i` (`i ∈ I`, `I` finite nonempty) have pairwise disjoint supports on
   every `≈_s`-class for `s ∈ S`, then
   ```latex
   val\Bigl(V,\sum_i T_i\Bigr)=\operatorname{soft}\Bigl(W(S),\bigl(val(V,T_i)\bigr)_i\Bigr),
   ```
   where `W(S)` is the Gaussian mean width of `S ⊂ ℝ²`,
   `W(S) = √(2π)·E[max_{x∈S}⟨g,x⟩]` for a standard Gaussian `g`, and
   ```latex
   \operatorname{soft}(w,(c_i))=
   \begin{cases}
   \max_i c_i, & w=0,\\[2pt]
   w\log\sum_i \exp(c_i/w), & w>0.
   \end{cases}
   ```
   (`W(S) ≥ 0` and `W({s}) = 0`.)

A **cold** price additionally satisfies `val(V^{a}, T) = a·val(V, T)` for the view `V^a` obtained
by scaling all sites by `a > 0`.

Consequences used repeatedly:

* **(monotonicity in the view)** `V ≤ W` implies `val(V,T) ≤ val(W,T)` — less information is
  never more expensive, and a pure integral kernel never increases the price;
* **(entry bound)** if `V` separates `X`, then `log v(T(x)) ≤ val(V,T)` for every `x`;
* **(full information)** `val(atom_s, T) = log v(T(x))` for an entry `x` maximizing `v(T(x))`;
  in particular `val(atom_s, 1) = 0`;
* **(trivial valuation)** if `v` is the trivial absolute value, then `val(V,T) ≥ 0` for every
  nonzero `T`, and `val(V, cT) = val(V,T)` for every nonzero `c`.

**This is the central structural fact:** a price controls `log v(entry)` for a *nonarchimedean*
`v`, and never an archimedean absolute value. The complex modulus admits no price at all, because
`v` is required to be nonarchimedean.

### 3.3 Graded arrays, sectors, cost, rate, pressure

Fix a field `K` and a price `val`. A **graded array** `A` consists of

* finite sets `L` (labels), `X` (row legs), `I` (tap legs);
* a label view `label` on `L`;
* placements `row : X → ℝ²`, `tap : I → ℝ²`;
* an additive **score** `σ : Deg(X,I) → ℝ`, where `Deg(X,I) = ℕ^{(X)} × ℕ^{(I)}`
  (finitely supported pairs, added componentwise);
* coefficients `c : L × Deg(X,I) → K`.

The **degree view** identifies `d = (d_row, d_tap)` and `d'` at site `s` iff
`d_row(x) = d'_row(x)` for every `x` with `row(x) = s` and `d_tap(i) = d'_tap(i)` for every `i`
with `tap(i) = s`.

For `n ≥ 1` and a total degree `d ∈ Deg(X,I)`, let `W_n(d)` be the set of words
`w : {1,…,n} → Deg(X,I)` with `Σ_i w(i) = d`. The **sector** is the tensor on
`L^n × W_n(d)` given by

```latex
S_{A,n,d}(\ell,w)=\prod_{i=1}^{n} c\bigl(\ell_i,w_i\bigr).
```

The **sector view** makes `(\ell,w)` and `(\ell',w')` equivalent at `s` iff `ℓ_i ≈_s ℓ'_i` in
`center(label)` for every `i`, and `w(i) ≈_s w'(i)` in the degree view for every `i`.

```latex
\mathrm{cost}_A(n,d)=val\bigl(\text{sector view},\,S_{A,n,d}\bigr),
\qquad
\mathrm{rate}_A(n,d)=\frac{\mathrm{cost}_A(n,d)+\sigma(d)}{n},
```

and the **pressure** is

```latex
\pi(A)=\sup\Bigl\{\mathrm{rate}_A(n,d)\ :\ n\ge 1,\ d\in Deg(X,I),\ S_{A,n,d}\neq 0\Bigr\}
\in \mathbb{R}\cup\{-\infty,+\infty\}.
```

### 3.4 The laws

All of the following are theorems of the calculus (proved; no hypotheses beyond the price axioms).

* **(L1) Products.** For arrays `A`, `B`, the product array `A ⊗ B` (labels `L × L'`, legs
  `X ⊔ X'`, `I ⊔ I'`, coefficients multiplied) satisfies `π(A ⊗ B) = π(A) + π(B)`.
* **(L2) No degree legs.** If `X = I = ∅` and `c ≠ 0`, then
  `π(A) = val(center(label), ℓ ↦ c(ℓ,0))`.
* **(L3) Reindexing.** Pressure is invariant under bijective relabeling and additive
  isomorphisms of the degree group.
* **(L4) Label.** If `B` is a label view with `B.center ≤ label` (i.e. no more informative than
  the array's own), replacing `label` by `B` does not increase the pressure.
* **(L5) Face.** If `ω : Deg → ℝ` is additive with `ω(d) ≥ 0` whenever `c(ℓ,d) ≠ 0`, then
  replacing `c(ℓ,d)` by `c(ℓ,d)·[ω(d) = 0]` does not increase the pressure.
* **(L6) Diagonal.** Let `A`, `B` have the same labels, let `r : Deg(Y,J) ≅+ Deg(X,I)` be an
  additive isomorphism and `u : Deg(X,I) → K`. Suppose `u` is pure over `A`'s degree view,
  `B`'s degree view is the pullback of `A`'s along `r`, `B`'s centered label view is no more
  informative than `A`'s, and `c_B(ℓ,e) = c_A(ℓ,r(e))·u(r(e))`. If
  ```latex
  \sigma_B(e)+\log v\bigl(u(r(e))\bigr)\ \le\ \sigma_A(r(e))+\eta
  \qquad\text{whenever } u(r(e))\neq 0,
  ```
  then `π(B) ≤ π(A) + η`.
* **(L7) Kernels.** Let `A`, `B` have the same labels, `R` a commutative semiring,
  `φ : R → K` a ring homomorphism with `v(φ(x)) ≤ 1` for all `x`, and
  `U : L × Deg(X,I) × Deg(Y,J) → R` pure over the product of `A`'s centered label view, `A`'s
  degree view and `B`'s degree view. Suppose the support of
  `d ↦ c_A(ℓ,d)·φ(U(ℓ,d,e))` is finite for every `(ℓ,e)`, that
  `c_B(ℓ,e) = Σ_d c_A(ℓ,d)·φ(U(ℓ,d,e))`, and that `B`'s centered label view is no more
  informative than `A`'s. If `σ_B(e) ≤ σ_A(d) + η` whenever
  `c_A(ℓ,d)·φ(U(ℓ,d,e)) ≠ 0`, then `π(B) ≤ π(A) + η`.
* **(L8) Kernels with a label change and a fresh copy.** The generalization of (L7) in which `B`
  has labels `L'`, `f : L → L'`, a view `B₀` on `L'` with `B₀ ∘ f ≤ center(label_A)`, a site `s`
  and a map `g : L' → Q` with `center(label_B) ≤ B₀ ⊔ (copy of g at s)`, and
  `U : L × Deg(X,I) × Deg(Y,J) × Q → R` pure over the product of `A`'s centered label view,
  `A`'s degree view, `B`'s degree view and the atom view of `Q` at `s`, with
  ```latex
  [g(\ell')=q]\cdot c_B(\ell',e)=\sum_{\ell:\ f(\ell)=\ell'}\ \sum_d c_A(\ell,d)\,\varphi\bigl(U(\ell,d,e,q)\bigr),
  ```
  gives `π(B) ≤ π(A) + η` under the analogous score comparison.
* **(L9) Convexity.** For arrays with the same coefficients and label view, if
  `row_C = s·row_A + t·row_B`, `tap_C = s·tap_A + t·tap_B`, `σ_C ≤ s·σ_A + t·σ_B` pointwise, and
  `s,t ≥ 0`, `s+t = 1`, then `π(C) ≤ s·π(A) + t·π(B)`.
* **(L10) Translation.** For a one-point label set, translating all row and tap placements by
  the same vector preserves the pressure.
* **(L11) Wire (the only exact evaluation).** For a one-point label set, one row leg `x`, one tap
  leg `i`, coefficients `c(ℓ,d) = [d_row(x) = d_tap(i)]`, and score
  `σ(d) = b·d_row(x)` with `b < 0`,
  ```latex
  \pi(A)=\lVert tap(i)-row(x)\rVert\cdot
  \log\frac{1}{1-\exp\!\bigl(b/\lVert tap(i)-row(x)\rVert\bigr)} .
  ```
* **(L12) Degree contraction.** A degree index may be contracted by a signed sum with an
  arbitrary multiplier `u`, paying `log v(u)` out of the score; the pressure does not increase.

### 3.5 The counting budget

The mechanism that makes (L7)/(L8) asymptotically free is:

* the price of a sum of `|t|` tensors exceeds the price of the cheapest summand by at most
  `W(S)·log|t|` (a consequence of axiom 5);
* in a kernel comparison, the source degrees contributing to a fixed target sector of `m·n`
  copies lie below `(m·n)·D` for a fixed `D`;
* `log #\{d' : d' ≤ n·d\} = o(n)`;
* `rate(n,d) ≤ rate(m·n, m·d)` (repeating a sector never lowers its rate).

Hence the comparison of rates carries an error `W(S)·log|t|/(m·n)` per copy, which tends to `0`.

### 3.6 What the calculus does **not** provide

No theorem of the calculus converts a pressure inequality into an inequality for a complex
absolute value, or for a real signed sum. Its outputs are inequalities between pressures and
prices; its only entrywise statement is the entry bound of §3.2, which controls `log v(entry)`
for a nonarchimedean `v`. Moreover, prices are monotone and subadditive, so they bound
magnitudes and are blind to signs: a price inequality cannot by itself distinguish cancellation
from non-cancellation.

---

## 4. What is already established on this route

### 4.1 The bare encoding

Let `A₀` be the array with

* labels `L = I_N = Chars(N) ⊔ {1}`, one row leg and one tap leg (`X = I = {∗}`,
  `Deg = ℕ × ℕ`), degree atoms `base = (1,0)` and `dir = (0,1)`;
* coefficients `c(χ, base) = D_χ`, `c(χ, dir) = conj P_χ`, `c(1, base) = 1`,
  `c(1, dir) = 0`, and `0` at every other degree;
* label view `⊥`, placements `row(∗) = tap(∗) = 0`, score `σ = 0`.

> **Theorem (floor).** For every plane price with the trivial absolute value, every nonzero
> sector of `A₀` has `cost = 0` and `rate = 0`, and `π(A₀) = 0`.

*Proof.* With `label = ⊥` and all placements at the origin, the sector view collapses to the
atom view at the origin, so `cost = log v(max entry) = log 1 = 0`; the one-copy sector at the
unit label and `base` is nonzero because `c(1, base) = 1`. ∎

> **Theorem (zero-score floor).** Under the trivial absolute value, every nonzero sector of a
> zero-score array has `rate ≥ 0`.

> **Proposition (unit-coordinate floor).** For `A₀`, `π(A₀) ≥ 0` for **every** price and
> **every** nonarchimedean `v`.

*Proof.* The one-copy sector at the unit label and `base` has value `1`; the entry bound gives
`cost ≥ log v(1) = 0`, hence `rate ≥ 0`. ∎

So a strict contraction (`π < 0`, or `η < 0` in (L6)–(L8)) on an encoding that still contains the
unit coordinate with value `1` and score `0` is impossible; a **negative score** (or a different
encoding) is necessary.

### 4.2 The transport theorem

Assume

> **(L) the family `(log p)_{p prime}` is algebraically independent over `ℚ̄`.**

(This follows from Schanuel's conjecture; unconditionally it is open, already for `log 2` and
`log 3`.)

Let `c_p ∈ ℚ ∩ [1/2, 1]` be nonzero rationals, and let `w_p = c_p·log p`. Under (L) the field
`F = ℚ̄(log p : p prime)` is a rational function field, so

```latex
\sigma(\log p)=c_p\log p,\qquad \sigma\big|_{\overline{\mathbb{Q}}}=\mathrm{id}
```

is an automorphism of `F`; it extends to an automorphism of `ℂ`, commutes with complex
conjugation on `F`, and fixes all roots of unity, hence all character values. For a price `P`
with valuation `v` set

```latex
v^\sigma(z)=v(\sigma^{-1}z),\qquad
P^\sigma.\mathrm{val}(V,T)=P.\mathrm{val}\bigl(V,\sigma^{-1}\circ T\bigr).
```

> **Theorem (transport).** `P^σ` is again a price (all five axioms, and the cold homogeneity
> when present, follow by applying `σ^{-1}` to every coefficient; kernel integrality follows from
> `v^σ(σz) = v(z)`; the trivial valuation is fixed), the transport is a bijection, and for every
> array `A`, with `A^σ` the array with coefficients `σ∘c` and all other data unchanged,
>
> ```latex
> \mathrm{cost}_{P^\sigma}(A^\sigma,n,d)=\mathrm{cost}_{P}(A,n,d),
> \qquad
> \pi_{P^\sigma}(A^\sigma)=\pi_{P}(A).
> ```

For the sign-probed sector of `A₀` — the `h`-copy sector of total degree `(h−1,1)` multiplied
entrywise by `f_h`, whose entries sum to `h(h−1)·φ(N)·T^×(N)` by Identity 2 — the transported
tensor differs entrywise by a multiplier read from the label word alone, visible at the origin,
of trivial absolute value `1` together with its inverse. Hence the two costs agree even at the
**same** trivial-valuation price.

### 4.3 A restricted no-go

Assume (L). There is a single family `w_p = c_p·log p` with

```latex
c_p\in\mathbb{Q}\cap[1/2,1],\qquad c_p\to 1,\qquad
\sum_{k\le x}\bigl|\Lambda(k)-\Lambda_w(k)\bigr|\le \frac{2x}{\log x}\quad(x\ge 2),
```

such that, for infinitely many even `N`,

```latex
\min\bigl\{|T_w(N)|,\ |B_w(N)|\bigr\}\ \ge\ 2^{-32}N ,
```

where `B_w = T_w + R_w` is the full weighted sum. The same construction gives, for the
**original** weights and infinitely many even `N_j`, the unconditional lower bound

```latex
\sum_{\substack{N_j/2<s<N_j\\(s,N_j)=1}}
\Bigl|\sum_{\substack{mn=N_j-s\\ m,n>U}} a_U(m)\Lambda(n)\Bigr|\,\Lambda(s)
\;\ge\;2^{-34}\,N_j\log\log N_j .
```

> **Theorem (restricted obstruction).** Assume (L). Let `H` be any predicate on the class of
> weight families `u` with `1/2 ≤ u_p/\log p ≤ 1`, `u_p/\log p → 1` and
> `Σ_{k≤x}|Λ(k) − Λ_u(k)| ≤ 2x/log x`, which is invariant under the transport of §4.2
> (including its auxiliary witnesses: prices, kernels, purity witnesses, score comparisons). If
> `H(log)` holds, then neither
>
> ```latex
> \forall u,\quad H(u)\Longrightarrow |T_u(N)|=o(N),
> \qquad\text{nor}\qquad
> \forall u,\quad H(u)\Longrightarrow |B_u(N)|=o(N)
> ```
>
> is true along the even integers.

The obstruction does **not** cover arguments that use `exp(log p) = p`, rational approximations to
logarithms, a price tied to a specified embedding, or score bounds that depend on the real
summands; and it is conditional on (L).

### 4.4 The score trap

Scores are free data. To see how much freedom they allow, list the real signed summands of
`T^×(N)` as `z_i`, take degree coordinates `e₀, e₊, e₋, e_{i,+}, e_{i,−}` all at the origin with a
single label, put coefficient `1` on

```latex
d_\pm=e_0+e_\pm+\sum_i e_{i,\pm},
```

and assign scores `−ε, 0, 0` on `e₀, e₊, e₋` and `±z_i/N` on `e_{i,±}`. For any existing
trivial-valuation price the atom view gives cost `0` on every live sector, and the pressure is
`|T^×(N)|/N − ε`. A comparison from the corresponding zero-score array with shift `−ε/2` would
then already require `|T^×(N)| ≤ εN/2`. This is not a proof of anything: it shows that a negative
pressure statement carries no arithmetic content unless the score is justified.

---

## 5. The gap

A solution must supply three pieces.

* **(E) An encoding of the correlation as a sector quantity.** For each even `N` (and each
  multiplicity `h`), an array, or a transform between arrays, whose sector values, rates or
  pressure *are*, or bound, the signed correlation `Σ_χ χ(−1)·D_χ·conj P_χ = φ(N)·T^×(N)`, or
  `splitDot(f_h, 1, a, b) = h(h−1)·φ(N)·T^×(N)`, in a form to which the laws of §3.4 apply.
  §4.1 encodes the two *legs*; it does not encode the sum over characters or the `h`-copy
  split-power form.
* **(C) A strictly contracting comparison.** A use of (L1)–(L12) yielding `π ≤ −δ` with `δ > 0`,
  or `π(B) ≤ π(A) + η` with `η < 0`, for a price that exists — a genuine score, valuation or
  placement gain rather than the `0` of §4.1.
* **(M) The magnitude bridge.** A theorem converting the pressure statement of (C) into
  `|T^×(N)| ≤ ε·N` for all sufficiently large even `N`.

(M) is the crux. Prices control `log v(entry)` for a nonarchimedean `v` and are blind to signs,
while the target is the archimedean size of a real signed sum. Any solution must explain how a
pressure statement becomes a bound on `|T^×(N)|` — for instance through a second, archimedean size
input combined with a divisibility/valuation input, through an exact evaluation (L11), through a
different coefficient field and valuation, or through a different encoding whose pressure is
computable and negative.

---

## 6. Known obstructions (do not redo)

1. **Nonarchimedean only.** Axiom 4 forces `v` to be nonarchimedean; the complex modulus admits
   no price, and the entry bound controls `log v(entry)` only.
2. **Floors.** The three statements of §4.1: under the trivial valuation a zero-score array has
   nonnegative rates, and the bare encoding has `π ≥ 0` for every price and every `v`.
3. **Transport obstruction.** §4.3, conditional on (L).
4. **The score trap.** §4.4.
5. **Gain + bridge + budget is a reformulation.** In the abstract "height/nonvanishing"
   formulation — a witness tensor whose signed pairing equals the Type-II sum, a gain statement
   `|pairing| ≥ εN ⟹ height ≥ εN`, and a height budget `o(N)` — the three conditions together are
   *equivalent* to the Type-II estimate. An interface of that shape is worth nothing unless its
   gain is discharged by new content.
6. **Same-entry obstruction.** A budget cannot be the archimedean log-size of the same nonzero
   integer that carries a large divisibility: `e·N ≤ r·log p ≤ log|A| ≤ δ·N` with `δ < e` is
   impossible.
7. **No pointwise gain.** The exact pointwise gain proposition is false at `N = 24`.
8. **Tensor-price route.** In the polynomial ("split-power") framework with algebraic-integer
   atoms and an Archimedean budget `K = h(D+F+H)`, the framework's own estimate yields a budget
   window that is nonempty exactly when the estimate already holds; the cheap-locus and proximity
   obligations are refuted at `N = 20` (`|T^×(20)| ≈ 2.634 > 2`); and a probe carrying the bridge
   as an identity is forced to be the sign probe of Identity 2, up to one invisible term. None of
   this transfers automatically to the sector calculus, but it is the reason the sector route is
   being explored.
9. **Algebraic values.** Any requirement that `T^×(N)` be algebraic is blocked at the level of
   Schanuel's conjecture: `T^×(20) = −log 3·log 11`, and the algebraic independence of two
   logarithms is open unconditionally.

---

## 7. Candidate levers, and what each would require

1. **A negative score with a justified transform.** Choose `σ` so that (L6)/(L7)/(L8) applies with
   `η < 0`. Requires a transform whose score inequality is a true statement about the arithmetic
   (not a definitional choice), a kernel pure over the relevant views, and a source array of known
   pressure. The counting budget of §3.5 then makes the comparison asymptotically free.
2. **Nontrivial placements or label view.** The only exact evaluation is (L11), in which the
   pressure depends on `‖tap − row‖` and on the score slope; placements also enter the Gaussian
   width. Requires an encoding in which the Goldbach constraint `s + mn = N` is expressed as a
   geometric coincidence of sites, and a price whose placement cost is meaningful.
3. **A different encoding of the correlation.** For example a two-copy product array (L1) whose
   sector at total degree `(h,h)` evaluates `splitDot`; a kernel image of a degree-free source
   (L2); or an encoding of the sum over characters as a single label-leg contraction. Requires
   exact sector-support statements and a comparison law that applies.
4. **A different coefficient field or valuation.** Work over a number field with a `p`-adic
   valuation, or replace `Λ(n) = log n` by an algebraic-integer surrogate. Requires re-proving
   Identity 1 over the new ring (the algebraic half of Identity 2 already holds over any
   commutative ring) and a valuation that sees the arithmetic; note obstruction 9.
5. **Divisibility plus archimedean size.** Force `p^M | value` by a `p`-adic argument and bound
   `|value|` archimedeanly. The calculus supplies the valuation side (the `log v(u)` term in
   (L6), (L12)); it does not supply the archimedean side. Requires two budgets on two different
   objects (obstruction 6).
6. **A direct analytic route.** The bilinear Kloosterman mechanism (Deshouillers–Iwaniec;
   Bombieri–Friedlander–Iwaniec) gives a power saving for bilinear forms with arbitrary
   coefficients, using only `L²` norms of the coefficients, and the parity barrier is not a no-go
   for it (Friedlander–Iwaniec). The task there is to put `T^×(N)` into Kloosterman form with
   well-factorable moduli in a range where the saving beats the main term. This would replace the
   framework rather than repair it.

---

## 8. What a solution must deliver

* A complete proof of (B), or of an (S2)-type reduction, or of an (S3)-type no-go, with all
  constants and with every external estimate either proved or cited precisely.
* A clear separation between what is proved, what is assumed, and what is numerical evidence.
* For (S2): the hypothesis `H` must be strictly weaker than (B); in particular, an interface whose
  gain statement is equivalent to (B) does not count (obstruction 5).
* For (S3): the class of arguments ruled out must be stated precisely, and the no-go must not be
  conditional on an unproved hypothesis without saying so.
* If the argument uses the calculus of §3, it must say which price is used and why that price
  exists; if it uses (L), it must say so.
* A machine-checked formalization is welcome but not required.

---

## Appendix. Notation

| symbol | meaning |
|---|---|
| `U` | `⌊N^{1/5}⌋` |
| `a_U(m)` | `Σ_{d|m, d>U} μ(d)` |
| `Λ`, `Λ_w` | von Mangoldt; `Λ_w(p^k) = w_p`, `0` elsewhere |
| `T^×(N)`, `R_N`, `T_II(N)` | unit-restricted, non-unit, and full Type-II sums |
| `D_χ`, `P_χ` | `Σ_{m,n>U, 2mn<N} a_U(m) Λ(n) χ(mn)` and `Σ_{N/2<s<N} Λ(s) χ(s)` |
| `I_N` | `Chars(N) ⊔ {1}` |
| `splitDot(f,j,a,b)` | `Σ_{i∈I_N^n} f(i)·[t^j] Π_k (a(i_k) + t b(i_k))` |
| `Deg(X,I)` | `ℕ^{(X)} × ℕ^{(I)}` |
| `S_{A,n,d}` | sector tensor `Π_i c(ℓ_i, w_i)` |
| `cost`, `rate`, `π` | price of the sector, `(cost + score)/n`, supremum of rates |
| `val(V,T)` | price of a tensor presented by a view |
| `W(S)` | Gaussian mean width of a finite set of sites |
| `soft(w,·)` | LogSumExp with width `w` |
| `(L)` | algebraic independence of `(log p)_p` over `ℚ̄` |
