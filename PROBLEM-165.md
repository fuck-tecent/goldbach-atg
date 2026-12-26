# Item 165 — a strictly contracting comparison in the sector calculus

**Status:** open (unstarted). **Difficulty (remaining effort, project scale):** ~1.0, where 1.0 is
the reference "hard unstarted synthetic construction" and closed nodes are 0.

This document is self-contained: it defines the arithmetic target, the calculus, the encodings
already available, exactly what Item 165 asks for, what is already proved to be impossible or
vacuous, and the acceptance criteria. Nothing outside this file is needed to read it.

---

## 0. Where this sits, and what counts as a solution

The route to the target estimate is a chain of four pieces:

* **(E) encoding** — present the arithmetic quantity as a *sector quantity* of a graded array. **Done.**
* **(C) contraction** — produce a *strictly contracting comparison* in the sector calculus, i.e. a
  pressure inequality with a negative budget. **This is Item 165. Open.**
* **(M) magnitude bridge** — convert the pressure inequality into a bound on the size of the
  arithmetic quantity. **Partly obstructed** (see §5, B4–B5).
* **(A) non-unit error** — control a secondary error term. **Done.**

Item 165 asks for (C) *by itself*: not the estimate, not the bridge — only a genuine, justified,
uniform contraction. Deliver exactly one of the following, and say which:

* **(C1) A construction.** An explicit graded array (or transform between graded arrays) and an
  explicit price, together with an application of one of the discharged laws (§2.4) that yields
  `pressure ≤ −δ` with `δ > 0`, uniformly in `N` for all sufficiently large even `N` (or with an
  explicit `δ(N)` and a stated positive lower bound), where every hypothesis of the applied law is a
  *true arithmetic statement* at that `N` and the array is a legitimate encoding of the correlation
  (§4).
* **(C2) A sharp conditional reduction.** A theorem of the form "if `H` then `pressure ≤ −δ`", with
  `H` explicit and checkable, and `H` strictly weaker than the target — in particular not a
  restatement of the estimate and not a free choice of the score (§5, B3).
* **(C3) A rigorous no-go.** A proof, with all constants, that the sector route as posed cannot
  produce a strict contraction; or that any contraction certificate of a natural, explicitly
  specified shape is impossible.

Partial deliveries are valuable and should be reported as partial.

---

## 1. The arithmetic target

For an even integer `N ≥ 4`, put

```latex
U=\lfloor N^{1/5}\rfloor,\qquad
a_m=\sum_{\substack{d\mid m\\ d>U}}\mu(d),
```

where `μ` is the Möbius function, and let `Λ` be the von Mangoldt function. The **Type-II sum** is

```latex
T(N)=\sum_{\substack{m,n>U\\ 2mn<N}} a_m\,\Lambda(n)\,\Lambda(N-mn).
```

The goal of the whole programme is

```latex
T(N)=o(N)\qquad\text{along even }N .
```

Write `T(N) = T^\times(N) + R_N`, where `T^\times(N)` keeps only the pairs with
`\gcd(N-mn,N)=1` and `R_N` is the complementary sum. The secondary term satisfies
`R_N = O_\eta(N^\eta)` (a kernel-checked bound of the shape
`|R_N| \le \tfrac{2}{\log 2}\sqrt{N}\,(\log N)^3` is available), so the target is equivalent to

```latex
T^\times(N)=o(N)\qquad\text{along even }N .
```

### 1.1 The exact character bridge

Let `χ` run over the Dirichlet characters modulo `N`, and set

```latex
D_\chi=\sum_{\substack{m,n>U\\ 2mn<N}} a_m\,\Lambda(n)\,\chi(mn),
\qquad
P_\chi=\sum_{N/2<s<N}\Lambda(s)\,\chi(s).
```

Then, **exactly** (no error term, no limiting argument):

```latex
\sum_{\chi}\chi(-1)\,D_\chi\,\overline{P_\chi}
\;=\;\varphi(N)\,T^\times(N).
```

This is the quantity the calculus must be made to see. For orientation, small values are:

| `N` | `T(N)` | `T^\times(N)` | `R_N` |
|---|---|---|---|
| 12 | −0.480453 | 0 | −0.480453 |
| 100 | −52.972617 | −52.492164 | −0.480453 |
| 2000 | −1436.270971 | −1435.790518 | −0.480453 |
| 20000 | −13614.205442 | −13618.905570 | 4.700128 |
| 50000 | −45038.878779 | −45038.878779 | 0.000000 |

Note `T^\times(20) = -\log 3\cdot\log 11 \approx -2.6344`; this value is used repeatedly as a
concrete test case below.

---

## 2. The sector calculus

Everything in this section is already proved (kernel-checked) and may be used freely.

### 2.1 Sites, layouts, views, purity

The **site set** is the Euclidean plane `S = ℝ²`.

* A **layout** `L` on a finite index set `X` is a family of equivalence relations
  `(\sim^L_s)_{s\in S}` on `X` which separates points (`x \sim_s y` for all `s` implies `x=y`) and
  has the gluing property (for every `x\in X` and every choice `f(s)\in X` there is `x'` with
  `x' \sim_s f(s)` for all `s`). Intuitively `X` is a product of the local quotients at the sites.
  Basic constructions: `atom(s,X)` (all information at the single site `s`), products, `n`-fold
  powers, pullback along an equivalence, pushforward along a site map. The **support** of `L` is
  the finite set of sites carrying information.
* A **view** `V` on `X` is the same kind of family of equivalence relations, but only required to
  have finitely many nontrivial sites (no separation/gluing axioms): it records *which data is
  visible at which site*. Order: `V \le W` ("`V` has at least as much information as `W`") iff
  `W.\mathrm{rel}_s(x,y) \Rightarrow V.\mathrm{rel}_s(x,y)`. The bottom `⊥` is "no information";
  `atom(s,X)` is "the whole datum at site `s`"; the **center** `V.\mathrm{center}` is
  `V \sqcup atom(0,X)` (the whole datum is also available at the origin). Views have products,
  powers and pullbacks. `V` **separates** if the family determines the point.
* A function `f : X \to A` is **available at `s`** if it is constant on the `\sim^V_s`-classes.
  A tensor `T : X \to K` is **pure** over `V` if it is a finite product
  `T(x) = c\prod_{i\in s} f_i(x)` of factors each available at some site, times a constant.

The site set carries the **Gaussian mean width**: for a finite nonempty `S \subset ℝ²`,

```latex
w(S)=\sqrt{2\pi}\;\mathbb{E}_{g\sim N(0,I)}\Bigl[\max_{x\in S}\langle g,x\rangle\Bigr],
\qquad w(\varnothing)=0 ,
```

so `w(\{s\})=0` for a single site.

### 2.2 Prices

Fix a field `K` and a **nonarchimedean** absolute value `v : K \to \mathbb{R}_{\ge 0}`
(nonarchimedeanness is part of the price data — there is no price over an Archimedean absolute
value). A **price** `p` assigns to every layout `L` and every tensor `T : X \to K` a value
`\mathrm{val}(L,T)\in\mathbb{R}\cup\{-\infty\}` such that:

1. **zero:** `\mathrm{val}(L,T)=-\infty \iff T=0`;
2. **tensor:** `\mathrm{val}(L_1\otimes L_2,\,T\otimes U)=\mathrm{val}(L_1,T)+\mathrm{val}(L_2,U)`;
3. **scalar:** `\mathrm{val}(L,cT)=\log v(c)+\mathrm{val}(L,T)`, with `\log 0=-\infty`;
4. **kernel monotonicity:** if `U(y)=\sum_x T(x)f(x,y)` with `f` pure over `L\otimes M` and
   `v(f(x,y))\le 1` for all `x,y`, then `\mathrm{val}(M,U)\le \mathrm{val}(L,T)`;
5. **direct sum:** for a nonempty finite site set `s`, a layout supported in `s`, and a block
   decomposition `(T_i)` (pairwise disjoint supports at each site of `s`),

   ```latex
   \mathrm{val}\Bigl(L,\sum_i T_i\Bigr)
   =\operatorname{soft}\bigl(w(s),(\mathrm{val}(L,T_i))_i\bigr),
   ```

   where `w` is the Gaussian mean width above and

   ```latex
   \operatorname{soft}(w,c)=
   \begin{cases}
   \max_i c_i, & w=0,\\[2mm]
   w\log\displaystyle\sum_i e^{c_i/w}, & w>0 .
   \end{cases}
   ```

Prices are used through **views**: `\mathrm{cost}(V,T)` is the price of the expansion of `T` over
the layout of `V`. Consequences that matter:

* **entry bound** (when `V` separates): `\log v(T(x)) \le \mathrm{cost}(V,T)` for every `x`;
* `\mathrm{cost}(V,cT)=\log v(c)+\mathrm{cost}(V,T)`;
* `\mathrm{cost}(atom(s,X),T)=\log v(T(x))` at a largest entry `x`;
* under the **trivial** absolute value (`v(x)=1` for `x\ne 0`), `\mathrm{cost}(V,T)\ge 0` for every
  nonzero `T`;
* summing over a block decomposition costs at most
  `w(s)\log |I|` on top of the best summand: there is `i` with
  `\mathrm{cost}(V,\sum_j T_j)\le \mathrm{cost}(V,T_i)+w(s)\log|I|`.

### 2.3 Graded arrays, sectors, cost, rate, pressure

A **graded array** `a` over `K` consists of

* a finite **label** set `L` with a label view;
* finite **row-leg** set `X` and **tap-leg** set `I`, with placements
  `\mathrm{row}:X\to\mathbb{R}^2`, `\mathrm{tap}:I\to\mathbb{R}^2`;
* an additive **score** `\sigma:\mathrm{Deg}(X,I)\to\mathbb{R}`, where
  `\mathrm{Deg}(X,I)=\mathbb{N}^{(X)}\times\mathbb{N}^{(I)}` (finitely supported
  `ℕ`-valued functions on `X` and on `I`);
* **coefficients** `a(l,d)\in K` for `l\in L`, `d\in\mathrm{Deg}(X,I)`.

For `n\ge 1` and a total degree `d`, the **sector** is the tensor on label tuples and degree words:

```latex
S_{a,n,d}\bigl((l_i)_{i<n},(d_i)_{i<n}\bigr)=\prod_{i<n} a(l_i,d_i),
\qquad \sum_{i<n} d_i=d .
```

Its **cost** is the price of this tensor in the **sector view**: the `n`-th power of the centered
label view, times the `n`-th power of the degree view (row leg `x` sits at `\mathrm{row}(x)`, tap leg
`i` at `\mathrm{tap}(i)`), pulled back along the word map. Then

```latex
\mathrm{rate}(n,d)=\frac{\mathrm{cost}(n,d)+\sigma(d)}{n},
\qquad
\mathrm{pressure}(a)=\sup_{\substack{n\ge 1,\ d\\ S_{a,n,d}\ne 0}}\mathrm{rate}(n,d),
```

the supremum being taken in `ℝ\cup\{\pm\infty\}`. Useful facts: the sector view separates;
`\mathrm{cost}(n,d)=-\infty` iff the sector is the zero tensor; for `n\ge 1` and a nonzero sector,
`\mathrm{cost}(n,d)=n\cdot\mathrm{rate}(n,d)-\sigma(d)`.

**Mind the supremum.** Pressure is a supremum over *all* copy numbers `n\ge 1` and *all* total
degrees `d` with a nonzero sector. A single sector with a large rate destroys a pressure bound, so a
contraction has to control every nonzero sector — which is exactly what the laws of §2.4 do.

### 2.4 The eleven laws (all discharged)

Write `P(a)` for the pressure of `a` with respect to a fixed price `p`.

1. **product:** `P(a\otimes b)=P(a)+P(b)`.
2. **finite:** if `\mathrm{Deg}(X,I)` is a singleton (no degree legs) and `a` is nonzero, then
   `P(a)` is the price of the coefficient tensor `l\mapsto a(l,0)` in the centered label view.
3. **reindex:** pressure is invariant under relabelling the label set and reindexing degrees by an
   additive equivalence, with the corresponding views and scores.
4. **label:** replacing the label view by a weaker one (`B.\mathrm{center}\le a.\mathrm{label}.\mathrm{center}`)
   can only decrease the pressure.
5. **face:** keeping only the degrees with `w(d)=0`, where `w` is an additive functional that is
   nonnegative on the support of `a`, can only decrease the pressure.
6. **diagonal:** let `r:\mathrm{Deg}(Y,J)\xrightarrow{\sim}\mathrm{Deg}(X,I)` be an additive
   equivalence and `u:\mathrm{Deg}(X,I)\to K` be pure over the degree view of `a`, with
   `b(l,e)=a(l,r(e))\,u(r(e))`, `b`'s degree view the pullback of `a`'s along `r`, and
   `b`'s centered label view `\le` `a`'s. If for all `e` with `u(r(e))\ne 0`

   ```latex
   \sigma_b(e)+\log v\bigl(u(r(e))\bigr)\le \sigma_a(r(e))+\eta,
   ```

   then `P(b)\le P(a)+\eta`.
7. **kernel:** let `\varphi:R\to K` be a ring homomorphism into the `v`-integral elements
   (`v(\varphi(x))\le 1`), let `U(l,d,e)\in R` be pure over
   `a.\mathrm{label}.\mathrm{center}\otimes a.\mathrm{degreeView}\otimes b.\mathrm{degreeView}`,
   with finite support in `d` for each `(l,e)`, and

   ```latex
   b(l,e)=\sum_d a(l,d)\,\varphi\bigl(U(l,d,e)\bigr).
   ```

   If `\sigma_b(e)\le \sigma_a(d)+\eta` whenever `a(l,d)\varphi(U(l,d,e))\ne 0`, then
   `P(b)\le P(a)+\eta`.
8. **kernel with a copy leg:** as (7), but the label set may change along a map `f:L\to L'` with a
   weaker label view, and an extra "copy" leg `Q` is read at a single site `s`; the kernel
   `U(l,d,e,j)` must be pure over
   `a.\mathrm{label}.\mathrm{center}\otimes a.\mathrm{degreeView}\otimes b.\mathrm{degreeView}\otimes atom(s,Q)`.
9. **convex:** if `c` has the coefficients and label view of both `a` and `b`, placements
   `c.\mathrm{row}=s\,a.\mathrm{row}+t\,b.\mathrm{row}`,
   `c.\mathrm{tap}=s\,a.\mathrm{tap}+t\,b.\mathrm{tap}` with `s,t\ge 0`, `s+t=1`, and
   `\sigma_c\le s\sigma_a+t\sigma_b` pointwise, then `P(c)\le sP(a)+tP(b)`.
10. **translate:** for a singleton label set, translating all degree legs by the same vector leaves
    the pressure unchanged.
11. **wire (the only exact evaluation):** for a singleton label set, a single row leg `x`, a single
    tap leg `i`, coefficients `a(l,d)=\mathbf{1}[d_1(x)=d_2(i)]` and score
    `\sigma(d)=b\cdot d_1(x)` with `b<0`,

    ```latex
    P(a)=\|\mathrm{tap}(i)-\mathrm{row}(x)\|\cdot
    \log\!\left(\frac{1}{1-\exp\!\bigl(b/\|\mathrm{tap}(i)-\mathrm{row}(x)\|\bigr)}\right).
    ```

    Note this value is **nonnegative**.

There is one further law, in the same family:

12. **degree contraction:** let `r:\mathrm{Deg}(X,I)\xrightarrow{\sim}\mathrm{Deg}(Y,J)\times B` be
    an additive equivalence, `u` pure over `a`'s degree view, and

    ```latex
    b(l,e)=\sum_{i\in B} a\bigl(l,r^{-1}(e,i)\bigr)\,u\bigl(r^{-1}(e,i)\bigr)
    ```

    (a signed sum over a contracted degree index, with an arbitrary multiplier `u`). If

    ```latex
    \sigma_b(e)+\log v\bigl(u(r^{-1}(e,i))\bigr)\le \sigma_a(r^{-1}(e,i))
    ```

    whenever the multiplier is nonzero, then `P(b)\le P(a)`: one may contract a degree index by a
    signed sum, paying `\log v(u)` out of the score.

### 2.5 The counting / budget half

The laws above are the "gain" side. The "budget" side is also discharged:

* **blocking.** For a transform (a kernel comparison) from `a` to `b` with budget `\eta`, and a
  nonzero output sector `(n,e)`, there is a constant `w` (the Gaussian mean width of a fixed finite
  site set) such that for every `m\ge 1` and every finite set `t` of source degrees containing all
  contributing ones, some `d\in t` has

  ```latex
  \mathrm{rate}_b(n,e)-\eta-w\,\frac{\log|t|}{mn}
  \;\le\;\mathrm{rate}_a(mn,d).
  ```

* **linear bound.** The contributing source degrees are bounded by `(mn)\cdot D` for a fixed degree
  `D`.
* **subexponential counting.** `\log\bigl|\{d'\le n\cdot d\}\bigr|/n\to 0`.
* **repeat.** If `S_{a,n,e}\ne 0`, then `S_{a,mn,m e}\ne 0` and
  `\mathrm{rate}_a(n,e)\le \mathrm{rate}_a(mn,me)`.

Consequently, the price of blocking a transform is `w\log|t|/(mn)=o(1)` per copy, and taking
`m\to\infty` in the blocking inequality recovers `P(b)\le P(a)+\eta`. **The budget half of the route
is therefore already available; only the gain is missing.**

### 2.6 What the calculus does *not* provide

* No theorem converts a pressure inequality into an inequality for a **complex absolute value** or
  for a **real signed sum**. The calculus compares pressures and prices; its only entrywise
  statement is the entry bound `\log v(T(x))\le \mathrm{cost}(V,T)`, for a nonarchimedean `v`.
* There is **no integrality, house or algebraicity requirement** anywhere in the framework. This is
  an advantage of the route (two obstructions that closed a different route are absent by
  construction), but it also means the framework has no built-in arithmetic rigidity.
* Prices are subadditive and monotone: they bound magnitudes and are blind to the signs in
  `\sum_\chi \chi(-1)D_\chi\overline{P_\chi}`. A price inequality alone cannot distinguish
  cancellation from non-cancellation.
* No concrete price has been constructed in this development. The ingredients exist (a
  position-homogeneous "cold" price on `ℂ` with the trivial valuation, built from a tight conic
  profile; admissible flexible prices for every nonarchimedean `v`; and an upgrade of a wire-tight
  admissible point to a full price with the direct-sum law), but no instance is exported. A solution
  should either instantiate a price or state its result conditionally and say so.

---

## 3. The encodings that are already available

### 3.1 The bare encoding of the two legs

Label set `L=\mathrm{Chars}(N)\sqcup\{1\}`; two degree atoms `e_1=(1,0)` and `e_2=(0,1)` in
`\mathrm{Deg}(\{\ast\},\{\ast\})\cong\mathbb{N}^2`; coefficients

```latex
a(\chi,e_1)=D_\chi,\qquad a(1,e_1)=1,\qquad
a(\chi,e_2)=\overline{P_\chi},\qquad a(1,e_2)=0,
```

and `0` at every other degree; trivial label view; all placements at the origin; score `0`.
The unit coordinate `a(1,e_1)=1` is what pins the floor of §5, B2.

### 3.2 The correlation as a single sector value

A one-label array with the single coefficient

```latex
\kappa=\varphi(N)\,T^\times(U,N)
```

at the degree `e_1+e_2`, zero elsewhere, trivial label view, origin placements, score `0`. Its
one-copy sector value at `e_1+e_2` is **exactly** `\varphi(N)T^\times(U,N)`. It is obtained from
the two-copy product of the bare encoding by a kernel transform (law 8) that contracts the two
label legs along the diagonal `\chi\mapsto(\chi,\chi)` with the integral multiplier `\chi(-1)` and
contracts the degree legs to `e_1+e_2`, with budget `\eta=0` and multiplier ring `ℤ`.

### 3.3 The `n`-copy form

For every `n`, the `n`-copy split-power form

```latex
\sum_{w} f(w)\prod_{k<n}\bigl(a(w_k)+t\,b(w_k)\bigr)\Big|_{t^1}
\;=\;n(n-1)\,\varphi(N)\,T^\times(U,N)
```

(for the sign probe `f` supported on tuples with exactly two equal character coordinates) is a
**signed sum of sector values** of the bare encoding at total degree
`(n-1)e_1+e_2`, and is also a single sector value of an explicit array obtained from the `n`-copy
tensor power of the bare encoding by a kernel transform.

All of these encodings have trivial label view, origin placements and zero score — which, by §5 B1,
forces pressure exactly `0` under the trivial valuation.

---

## 4. What Item 165 asks for, precisely

Produce a graded array `b` (or a transform `a\to b` between graded arrays) and a price `p` over some
nonarchimedean absolute value `v` such that:

* **(i) it is an encoding.** A sector value of `b` (or a signed sector sum, or a split-power form
  built from `b`) equals `\varphi(N)T^\times(N)`, or a nonzero multiple of it — i.e. `b` genuinely
  encodes the correlation at that `N`, as in §3. Note B5: a class of encodings closed under nonzero
  scaling is obstructed, so the intended target is the **normalized** encoding, whose sector value
  is exactly `\varphi(N)T^\times(N)`.
* **(ii) it contracts.** `P_p(b)\le -\delta` for some `\delta>0`, or `P_p(b)\le P_p(a)+\eta` with
  `\eta<0`, obtained by an application of one of the laws of §2.4.
* **(iii) the price exists.** `p` is an actual price (or its existence is proved), not an
  uninterpreted hypothesis.
* **(iv) the gain is justified.** Every hypothesis of the applied law is a **true arithmetic
  statement** at that `N`. In particular, a score chosen so that the score inequality holds by
  definition does not count (§5, B3).
* **(v) the gain is uniform in `N`.** It holds for all sufficiently large even `N`, with `\delta`
  bounded away from `0` (or with an explicit `\delta(N)` and a stated positive lower bound); the
  character alphabet, the modulus, the coefficients and the target all vary with `N`, and the
  eventual thresholds of §2.5 must be controlled accordingly.

Why it is needed: the magnitude-bridge step (M) consumes a pressure inequality with a strictly
negative budget; the counting half (§2.5) already makes the transform overhead `o(1)` per copy, so
the only missing positive input is a genuine gain.

**A typical shape of a (C1) solution.** Take as source `a` one of the encodings of §3, whose
pressure is known: `P(a)=0` for every price over the trivial valuation (B1), or
`P(a)=\log v(\varphi(N)T^\times)` for a nontrivial `v` (B5). Apply law 6, 7, 8 or 12 with a
multiplier or kernel `u` that is *arithmetically forced* — for instance an integral multiplier
`\chi(-1)`, or a kernel contracting the label legs along the diagonal, or a degree contraction whose
multiplier is dictated by the additive constraint `s+mn=N` — and with an output score `\sigma_b`
satisfying `\sigma_b(e)+\log v(u)\le \sigma_a(d)+\eta` for some `\eta<0`. Then
`P(b)\le P(a)+\eta`, and §2.5 makes the overhead `o(1)` per copy. **The whole content of the problem
is to make `\eta<0` a true statement about the arithmetic at `N`, rather than a choice of the
encoding.**

---

## 5. What is already proved to be impossible or vacuous

These are kernel-checked boundary facts. A solution should not re-derive them.

**B1 — exact zero under the trivial valuation.** Let `a` have trivial label view, all placements at
the origin and zero score. For every nonzero sector, the entry bound gives
`\mathrm{cost}\ge \log v(\text{entry})` and the atom view at the origin gives
`\mathrm{cost}\le \log v(\text{entry})`; under the trivial absolute value both are `0`. Hence every
nonzero sector has rate `0` and

```latex
P(a)=0
```

(and `P(a)=-\infty` for the zero array). This holds for **every** price over the trivial valuation
and for **every** encoding of the shape above, including all of §3. Therefore a strict contraction on
such an encoding requires a nonzero (negative) score, nontrivial placements, or a nontrivial label
view — whatever the encoding.

**B2 — the floor, for every absolute value.** For every absolute value `v`, every price `p` over
`v`, every array `a` and every nonzero coefficient `a(l,d)`,

```latex
\log v\bigl(a(l,d)\bigr)+\sigma(d)\;\le\;P_p(a).
```

In particular a zero-score array with a coefficient equal to `1` has `P_p(a)\ge 0`. Applied to the
bare encoding (unit coordinate `a(1,e_1)=1`), this says a strict contraction on the bare encoding
can never come from the absolute value alone.

**B3 — a free score is not a contraction.** Replacing the score of the correlation encoding of §3.2
by `\sigma(d)=-\delta\,(d_1+d_2)` gives, for every price over the trivial valuation,

```latex
P=-\;2\delta .
```

So the hypothesis "`P\le-\delta`" is satisfiable for free, for every `\delta>0` and every `N`. A
solution must therefore *justify* the score (or the placement, or the label view) as a statement
about the arithmetic; otherwise (C) is a restatement and carries no information.

**B4 — scale invariance under the trivial valuation.** Under the trivial valuation, for every
`c\ne 0`,

```latex
P(\mathrm{scale}_c\,a)=P(a),
\qquad
S_{\mathrm{scale}_c a,n,d}=c^n\,S_{a,n,d},
```

where `\mathrm{scale}_c` multiplies every coefficient by `c`. Hence, on a class of encodings closed
under nonzero scaling, no statement of the form

```latex
P(a)\le-\delta\ \Longrightarrow\ \bigl|S_{a,n,d}(z)\bigr|\le B
```

can hold. Moreover, a statement of the literal form "`P\le-\delta` implies
`|T^\times(N)|\le\varepsilon N`" has a satisfiable hypothesis by B3, so it implies the estimate for
every `N` and is equivalent to it: it is the estimate, not a bridge.

**B5 — magnitude-sensitive valuations do not help.** For **every** absolute value `v` and every
price `p` over `v`,

```latex
\mathrm{cost}(\mathrm{scale}_c a)=\log v(c^n)+\mathrm{cost}(a),
\qquad
\mathrm{rate}(\mathrm{scale}_c a)=\mathrm{rate}(a)+\log v(c),
\qquad
P(\mathrm{scale}_c a)=P(a)+\log v(c).
```

Consequently:

* a price is scale-blind **exactly** when `v` is the trivial absolute value; every nontrivial `v`
  sees coefficient magnitude;
* for the correlation encoding of §3.2 the pressure is computed exactly, for every `v` and every
  price:

  ```latex
  P_p(\text{correlation encoding})=\log v\bigl(\varphi(N)T^\times(U,N)\bigr),
  ```

  so the contraction statement "`P\le-\delta`" is equivalent to
  `v(\varphi(N)T^\times(U,N))\le e^{-\delta}` — a **valuation** statement about the correlation, not
  an Archimedean one;
* if some `c_0` satisfies `v(c_0)<1` **and** `|c_0|>1`, where `|\cdot|` is the usual complex
  modulus — which is automatic for every valuation nontrivial on `ℚ` (a nonarchimedean `v` has
  `v(n)\le 1` on the integers, so nontriviality on `ℚ` forces `v(q)<1` for some prime `q\ge 2`, and
  `|q|=q>1`), in particular for every Dwork/Artin–Hasse type valuation — then scaling by `c_0^k`
  drives the pressure to `-\infty` while the encoded magnitude grows like `|c_0|^{kn}`. Hence on a
  scale-closed class no statement "`P\le-\delta` implies `|S|\le B`" holds, and this needs **no**
  free score choice: the scaling itself supplies the contraction. A contraction obtained by
  rescaling the coefficients is therefore worthless.
* The only escape from the scaling argument is a **normalization**: a class in which the encoded
  sector value is fixed exactly (equivalently, a coefficient is fixed to `1`) is not scale-closed.

**B6 — the Archimedean candidate is not a candidate.** Nonarchimedeanness is part of the price
data, so there is no price over the complex modulus: the price can never read an Archimedean
coefficient magnitude, only a nonarchimedean one.

**B7 — surrounding obstructions that constrain any justification.**

* An abstract "gain + bridge + budget" interface of the usual height type is **equivalent** to the
  open estimate, so an interface is worth something only if its gain is discharged by new content.
* The exact pointwise gain proposition is **false** at `N=24`
  (`|T(24)|=2(\log 2)^2\approx 0.9609>3/4`, while the corresponding fixed height is
  `\approx 0.6533<3/4`): do not look for a pointwise gain.
* In the "certificate" formulation the gain is a size comparison
  (`|\text{signed value}|\le \text{independent degree}`) which, at the natural degree `N^{4/5}`, is a
  **power saving** — strictly stronger than `o(N)`. Beware of formulations that quietly demand more
  than `o(N)`.
* Any requirement that `T^\times(N)` be an algebraic number is at Schanuel level.
* A Galois-invariant (transport-invariant) predicate on the weight class is obstructed, conditional
  on algebraic independence of the logarithms of the primes; a predicate stable under sparse
  rational changes of the prime weights is obstructed unconditionally.
* The one-dimensional "wire geometry" conditions do not imply the estimate: a tuple satisfying all
  of them in limiting form has `|T^\times(20)|=2.6344>2=\varepsilon N`.

---

## 6. Candidate levers, and what each would require

1. **A negative score with a justified transform.** Choose `\sigma` so that a diagonal or kernel
   comparison (laws 6–8, 12) applies with `\eta<0`. Requires: a transform whose score inequality is
   a *true statement about the arithmetic* (not a definitional choice), a kernel pure over the
   relevant views, and a source array whose pressure is known. The counting half then makes the
   comparison asymptotically free. This is the most natural lever and the one B3 makes hardest.
2. **Nontrivial placements.** The only exact evaluation is the wire law (law 11), in which the
   pressure is
   `\|\mathrm{tap}-\mathrm{row}\|\cdot\log\bigl(1/(1-e^{b/\|\mathrm{tap}-\mathrm{row}\|})\bigr)`
   with `b<0`, and placements interact with the Gaussian mean width. Requires: an encoding in which
   the additive constraint `s+mn=N` is expressed as a *geometric coincidence of sites*, and a price
   whose placement cost is meaningful (a position-homogeneous "cold" price satisfies
   `\mathrm{val}(L.\mathrm{map}(a\cdot),T)=a\,\mathrm{val}(L,T)`).
3. **A different encoding of the correlation.** For instance a two-copy product (law 1), a kernel
   image of a degree-free source (laws 2 and 8), or an encoding of the sum over characters as a
   single label-leg contraction. Requires exact sector-support statements and a comparison law that
   applies — and note B1: with trivial label view, origin placements and zero score the pressure is
   `0` whatever the encoding, so a negative pressure requires a nonzero score, nontrivial placements
   or a nontrivial label view.
4. **A different coefficient field or valuation.** Work over a number field with a `p`-adic
   valuation (the Dwork/Artin–Hasse machinery is the relevant neighbour). By B5 this makes the
   pressure exactly `\log v(\varphi(N)T^\times)`; the contraction statement is then a valuation
   statement, and the contraction must not come from rescaling. Note also that the literal
   coefficients contain `\Lambda(r)=\log p`, which is transcendental, so a `p`-adic reading requires
   a prime-power repair of the coordinates (separate `A_\chi(r)`, `B_\chi(s)` with the logarithmic
   weights kept outside the coordinates).
5. **Divisibility plus Archimedean size.** The classical way to bound a signed sum: force
   `q^M\mid\text{value}` for a prime `q` by a `q`-adic argument and bound `|\text{value}|`
   Archimedeanly. The framework supplies the valuation side (`\log v(u)` in law 6 and in law 12); it
   does not supply the Archimedean side. Requires two budgets on two **different** objects, and an
   explicit account of how they combine.
6. **The exact evaluation (law 11)** in an encoding whose pressure is computable and negative.

---

## 7. Acceptance criteria

* **Deliver exactly one of (C1), (C2), (C3)** from §0, and say which. Partial results should be
  reported as partial.
* **The price must exist or be constructed.** If a statement quantifies over prices, either
  instantiate one or say explicitly that the statement is conditional on its existence.
* **No hidden choice that changes the mathematics.** In particular a score chosen so that the score
  inequality holds by definition does not count as a contraction (B3), and a contraction obtained by
  rescaling the coefficients does not count either (B5).
* **Uniformity in `N`** must be accounted for explicitly, including the eventual thresholds of the
  counting half (§2.5).
* **Statement discipline.** State exactly what is proved, with the hypotheses visible. Do not claim
  a Type-II estimate unless it is actually proved, and do not claim that a pressure bound yields
  `T(N)=o(N)` unless the magnitude bridge is proved as well.
* **Numerics.** Any numerical claim must be reproducible and labelled as evidence, not proof.

---

## 8. Notation and glossary

| symbol | meaning |
|---|---|
| `N` | even integer, the additive target |
| `U=\lfloor N^{1/5}\rfloor` | cutoff |
| `a_m=\sum_{d\mid m,\,d>U}\mu(d)` | truncated Möbius weight |
| `T(N)`, `T^\times(N)`, `R_N` | Type-II sum, its unit-restricted part, the non-unit remainder |
| `D_\chi`, `P_\chi` | character sums of §1.1; `\sum_\chi\chi(-1)D_\chi\overline{P_\chi}=\varphi(N)T^\times(N)` |
| `v` | nonarchimedean absolute value on the coefficient field `K` |
| `w(S)` | Gaussian mean width of a finite site set |
| `\operatorname{soft}` | LogSumExp direct-sum aggregation at width `w` |
| `a(l,d)`, `\sigma(d)` | coefficient and score of a graded array |
| `S_{a,n,d}` | sector tensor at `n` copies and total degree `d` |
| `\mathrm{cost}`, `\mathrm{rate}`, `P` | price of a sector, `(cost+score)/n`, supremum of rates over nonzero sectors |
| `e_1=(1,0)`, `e_2=(0,1)` | the two degree atoms (base side, direction side) |
| `\mathrm{scale}_c a` | the array with all coefficients multiplied by `c` |
