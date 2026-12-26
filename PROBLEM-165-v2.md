# Item 165 (second round) — resolve the contraction node completely

**Status:** open. **Difficulty (remaining effort):** ~1.0, where 1.0 is the reference "hard unstarted
synthetic construction" and closed nodes are 0.

This document is self-contained: nothing outside it is needed. It states the arithmetic target, the
calculus, the encodings, **what is already established and must not be re-derived**, the three
acceptance criteria in their sharp form, and the deliverable. A first round of this problem produced
two results, recorded below as B7 and B8: an *exact* pressure computation for the natural encoding,
and a *scoped* no-go for one family of certificates. This round asks for a **complete** resolution
of the node.

---

## 0. What is being asked, and what counts as a solution

The node asks for a **strictly contracting comparison** in the sector calculus: an array (or a
transform between arrays) and a price under which the pressure is strictly negative, or strictly
smaller than that of a comparison array — as a *true statement about the arithmetic*, not as a
choice of the encoding's own data.

The three acceptance criteria are unchanged:

* **(C1) A construction.** An explicit array or transform, and an existing price, with an
  application of one of the discharged laws giving `P ≤ −δ`, `δ > 0`, uniformly for all sufficiently
  large even `N` (or an explicit `δ(N)` with a stated positive lower bound), every hypothesis of the
  applied law being a true arithmetic statement at that `N`.
* **(C2) A sharp conditional reduction.** A theorem "if `H` then `P ≤ −δ`", with `H` explicit,
  checkable, strictly weaker than the target, and satisfying the non-vacuity conditions of §5.2.
* **(C3) A rigorous no-go.** A proof, with all constants, that the sector route as posed cannot
  produce a strict contraction.

### The deliverable for this round

The three criteria are **not independent**: a strong (C3) implies that (C1) is impossible; a (C1)
falsifies (C3) and makes (C2) moot; a (C2) whose hypothesis is freely satisfiable is equivalent to
the estimate itself (B3, B4). So three separate attempts would be the wrong shape. Deliver:

```text
(T)  Exactly one decisive theorem, of one of the following shapes.

     (T-no)   For every array b that encodes the correlation in the sense of §3, and every price
              p over every nonarchimedean absolute value v,  P_p(b) ≥ 0.
     (T-yes)  There exist an array b and a price p with P_p(b) ≤ −δ for some δ > 0, uniformly for
              all sufficiently large even N, the hypotheses of the applied law being true
              arithmetic statements at N.
     (T-cond) A conditional reduction whose hypothesis H satisfies the non-vacuity conditions
              N1–N5 of §5.2.

(V)  A verdict table with one row per criterion (C1), (C2), (C3), each row being one of
     "delivered", "refuted", or "reduced to <explicit obligation>", and each verdict justified by a
     corollary of (T).

(P)  An explicit list of what remains open. A partial result is acceptable, but it must be
     reported as partial: name the criterion it partially settles, the exact class it covers, and
     the remaining obligation.
```

**Depth over coverage.** One deep theorem is worth more than three shallow attempts. If you cannot
close the node, say precisely which criterion is partially settled and what the remaining obligation
is; do not pad.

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

The goal of the whole programme is `T(N)=o(N)` along even `N`. Writing `T(N)=T^\times(N)+R_N`, where
`T^\times(N)` keeps only the pairs with `\gcd(N-mn,N)=1`, the secondary term satisfies
`R_N=O_\eta(N^\eta)` (a bound of the shape `|R_N|\le \tfrac{2}{\log 2}\sqrt{N}\,(\log N)^3` is
available), so the target is equivalent to

```latex
T^\times(N)=o(N)\qquad\text{along even }N .
```

### 1.1 The exact character bridge

With `χ` running over the Dirichlet characters modulo `N`,

```latex
D_\chi=\sum_{\substack{m,n>U\\ 2mn<N}} a_m\,\Lambda(n)\,\chi(mn),
\qquad
P_\chi=\sum_{N/2<s<N}\Lambda(s)\,\chi(s),
```

one has, **exactly**,

```latex
\sum_{\chi}\chi(-1)\,D_\chi\,\overline{P_\chi}
\;=\;\varphi(N)\,T^\times(N).
```

### 1.2 Difficulty calibration

Numerically `|T(N)|/N` shows no visible decay at accessible `N`:

| `N` | 100 | 2000 | 8000 | 20000 | 50000 | 10⁵ | 2·10⁵ | 5·10⁵ | 10⁶ |
|---|---|---|---|---|---|---|---|---|---|
| `T(N)/N` | −0.53 | −0.72 | −1.02 | −0.68 | −0.90 | −0.95 | −0.69 | −0.45 | −0.50 |

So the estimate demands cancellation of a term of size `N`; the required cancellation is
PNT-scale or harder. (This is a numerical observation, not a proof of anything.)

---

## 2. The sector calculus

Everything in this section is already proved and may be used freely.

### 2.1 Sites, layouts, views, purity

The **site set** is the Euclidean plane `S=ℝ²`.

* A **layout** `L` on a finite index set `X` is a family of equivalence relations
  `(\sim^L_s)_{s\in S}` on `X` which separates points and has the gluing property (for every
  `x\in X` and every choice `f(s)\in X` there is `x'` with `x'\sim_s f(s)` for all `s`); intuitively
  `X` is a product of the local quotients at the sites. Basic constructions: `atom(s,X)` (all
  information at the single site `s`), products, `n`-fold powers, pullback along an equivalence,
  pushforward along a site map.
* A **view** `V` on `X` is the same kind of family, required only to have finitely many nontrivial
  sites: it records *which data is visible at which site*. Order: `V\le W` iff
  `W.\mathrm{rel}_s(x,y)\Rightarrow V.\mathrm{rel}_s(x,y)` (so `V` has at least as much information
  as `W`). `⊥` is "no information"; `atom(s,X)` is "the whole datum at site `s`"; the **center**
  `V.\mathrm{center}=V\sqcup atom(0,X)` adds the whole datum at the origin. `V` **separates** if the
  family determines the point.
* A function is **available at `s`** if it is constant on the `\sim^V_s`-classes. A tensor `T` is
  **pure** over `V` if `T(x)=c\prod_{i\in s}f_i(x)` with each `f_i` available at some site.

The site set carries the **Gaussian mean width**: for a finite nonempty `S\subsetℝ²`,

```latex
w(S)=\sqrt{2\pi}\;\mathbb{E}_{g\sim N(0,I)}\Bigl[\max_{x\in S}\langle g,x\rangle\Bigr],
\qquad w(\varnothing)=0,
```

so `w(\{s\})=0`.

### 2.2 Prices

Fix a field `K` and a **nonarchimedean** absolute value `v:K\to\mathbb{R}_{\ge0}`
(nonarchimedeanness is part of the price data). A **price** `p` assigns to every layout `L` and
tensor `T:X\to K` a value `\mathrm{val}(L,T)\in\mathbb{R}\cup\{-\infty\}` with:

1. **zero:** `\mathrm{val}(L,T)=-\infty\iff T=0`;
2. **tensor:** `\mathrm{val}(L_1\otimes L_2,T\otimes U)=\mathrm{val}(L_1,T)+\mathrm{val}(L_2,U)`;
3. **scalar:** `\mathrm{val}(L,cT)=\log v(c)+\mathrm{val}(L,T)`, with `\log 0=-\infty`;
4. **kernel monotonicity:** if `U(y)=\sum_x T(x)f(x,y)` with `f` pure over `L\otimes M` and
   `v(f)\le 1` entrywise, then `\mathrm{val}(M,U)\le \mathrm{val}(L,T)`;
5. **direct sum:** for a nonempty finite site set `s`, a layout supported in `s` and a block
   decomposition `(T_i)` (pairwise disjoint supports at each site of `s`),

   ```latex
   \mathrm{val}\Bigl(L,\sum_i T_i\Bigr)=\operatorname{soft}\bigl(w(s),(\mathrm{val}(L,T_i))_i\bigr),
   ```

   where `\operatorname{soft}(w,c)=\max_i c_i` for `w=0` and
   `\operatorname{soft}(w,c)=w\log\sum_i e^{c_i/w}` for `w>0`.

Prices are used through views: `\mathrm{cost}(V,T)` is the price of the expansion of `T` over the
layout of `V`. Consequences: the **entry bound** `\log v(T(x))\le\mathrm{cost}(V,T)` when `V`
separates; `\mathrm{cost}(V,cT)=\log v(c)+\mathrm{cost}(V,T)`;
`\mathrm{cost}(atom(s,X),T)=\log v(T(x))` at a largest entry; under the trivial absolute value
`\mathrm{cost}(V,T)\ge0` for every nonzero `T`; and for any finite family `(T_j)` supported in `s`
there is `i` with
`\mathrm{cost}(V,\sum_j T_j)\le\mathrm{cost}(V,T_i)+w(s)\log(\#\{j\})`.

### 2.3 Graded arrays, sectors, cost, rate, pressure

A **graded array** `a` over `K` consists of a finite label set `L` with a label view; finite row-leg
and tap-leg sets `X`, `I` with placements `\mathrm{row}:X\toℝ²`, `\mathrm{tap}:I\toℝ²`; an additive
**score** `\sigma:\mathrm{Deg}(X,I)\toℝ`, where
`\mathrm{Deg}(X,I)=\mathbb{N}^{(X)}\times\mathbb{N}^{(I)}`; and coefficients `a(l,d)\in K`.

For `n\ge1` and a total degree `d`, the **sector** is

```latex
S_{a,n,d}\bigl((l_i)_{i<n},(d_i)_{i<n}\bigr)=\prod_{i<n}a(l_i,d_i),
\qquad \sum_{i<n}d_i=d .
```

Its **cost** is the price of this tensor in the **sector view** (the `n`-th power of the centered
label view times the `n`-th power of the degree view, pulled back along the word map). Then

```latex
\mathrm{rate}(n,d)=\frac{\mathrm{cost}(n,d)+\sigma(d)}{n},
\qquad
\mathrm{pressure}(a)=\sup_{\substack{n\ge1,\ d\\ S_{a,n,d}\ne0}}\mathrm{rate}(n,d).
```

The sector view separates; `\mathrm{cost}(n,d)=-\infty` iff the sector is zero; for `n\ge1` and a
nonzero sector, `\mathrm{cost}(n,d)=n\cdot\mathrm{rate}(n,d)-\sigma(d)`.

**Mind the supremum.** Pressure is a supremum over *all* copy numbers and *all* total degrees with a
nonzero sector, so a contraction must control every nonzero sector.

### 2.4 The laws (all discharged)

Write `P(a)` for the pressure of `a` with respect to a fixed price.

1. **product:** `P(a\otimes b)=P(a)+P(b)`.
2. **finite:** if `\mathrm{Deg}(X,I)` is a singleton and `a\ne0`, then `P(a)` is the price of
   `l\mapsto a(l,0)` in the centered label view.
3. **reindex:** pressure is invariant under relabelling and additive reindexing of degrees.
4. **label:** weakening the label view cannot increase the pressure.
5. **face:** keeping only the degrees with `w(d)=0`, where `w` is additive and nonnegative on the
   support, cannot increase the pressure.
6. **diagonal:** with `r:\mathrm{Deg}(Y,J)\xrightarrow{\sim}\mathrm{Deg}(X,I)` additive, `u` pure
   over `a`'s degree view, `b(l,e)=a(l,r(e))u(r(e))`, `b`'s degree view the pullback of `a`'s and
   `b`'s centered label view `\le` `a`'s: if

   ```latex
   \sigma_b(e)+\log v\bigl(u(r(e))\bigr)\le \sigma_a(r(e))+\eta
   ```

   whenever `u(r(e))\ne0`, then `P(b)\le P(a)+\eta`.
7. **kernel:** with `\varphi:R\to K` into the `v`-integral elements, `U(l,d,e)\in R` pure over
   `a.\mathrm{label}.\mathrm{center}\otimes a.\mathrm{degreeView}\otimes b.\mathrm{degreeView}`,
   finite support in `d`, and `b(l,e)=\sum_d a(l,d)\varphi(U(l,d,e))`: if
   `\sigma_b(e)\le\sigma_a(d)+\eta` whenever `a(l,d)\varphi(U(l,d,e))\ne0`, then
   `P(b)\le P(a)+\eta`.
8. **kernel with a copy leg:** as (7), but the label set may change along a map with a weaker label
   view, and an extra leg `Q` is read at a single site `s`; the kernel must be pure over
   `a.\mathrm{label}.\mathrm{center}\otimes a.\mathrm{degreeView}\otimes b.\mathrm{degreeView}\otimes atom(s,Q)`.
9. **convex:** joint convexity in the placements and in the scores.
10. **translate:** for a singleton label set, translating all degree legs leaves the pressure
    unchanged.
11. **wire (the only exact evaluation):** for a singleton label set, one row leg `x`, one tap leg
    `i`, coefficients `a(l,d)=\mathbf{1}[d_1(x)=d_2(i)]` and score `\sigma(d)=b\cdot d_1(x)` with
    `b<0`,

    ```latex
    P(a)=\|\mathrm{tap}(i)-\mathrm{row}(x)\|\cdot
    \log\!\left(\frac{1}{1-\exp\!\bigl(b/\|\mathrm{tap}(i)-\mathrm{row}(x)\|\bigr)}\right),
    ```

    a **nonnegative** value.
12. **degree contraction:** with `r:\mathrm{Deg}(X,I)\xrightarrow{\sim}\mathrm{Deg}(Y,J)\times B`
    additive, `u` pure over `a`'s degree view, and
    `b(l,e)=\sum_{i\in B}a(l,r^{-1}(e,i))u(r^{-1}(e,i))`: if
    `\sigma_b(e)+\log v(u(r^{-1}(e,i)))\le\sigma_a(r^{-1}(e,i))` whenever the multiplier is
    nonzero, then `P(b)\le P(a)`. One may contract a degree index by a signed sum, paying
    `\log v(u)` out of the score.

### 2.5 The counting / budget half

* **blocking:** for a transform from `a` to `b` with budget `\eta` and a nonzero output sector
  `(n,e)`, there is a constant `w` such that for every `m\ge1` and every finite set `t` of source
  degrees containing all contributing ones, some `d\in t` has

  ```latex
  \mathrm{rate}_b(n,e)-\eta-w\,\frac{\log|t|}{mn}\le \mathrm{rate}_a(mn,d).
  ```

* **linear bound:** contributing source degrees are bounded by `(mn)\cdot D` for a fixed `D`.
* **subexponential counting:** `\log\bigl|\{d'\le n\cdot d\}\bigr|/n\to0`.
* **repeat:** `S_{a,n,e}\ne0` implies `S_{a,mn,me}\ne0` and
  `\mathrm{rate}_a(n,e)\le\mathrm{rate}_a(mn,me)`.

So the price of blocking a transform is `w\log|t|/(mn)=o(1)` per copy. **The budget half of the route
is available; only the gain is missing.**

### 2.6 What the calculus does *not* provide

No theorem converts a pressure inequality into an inequality for a complex absolute value or a real
signed sum; the only entrywise statement is the entry bound, for a nonarchimedean `v`. There is no
integrality, house or algebraicity requirement anywhere. Prices are subadditive and monotone: they
bound magnitudes and are blind to the signs in `\sum_\chi\chi(-1)D_\chi\overline{P_\chi}`. No
concrete price has been constructed; the ingredients exist (a position-homogeneous "cold" price with
the trivial valuation; admissible flexible prices for every nonarchimedean `v`; an upgrade of a
wire-tight admissible point to a full price), but no instance is exported.

---

## 3. The encodings

### 3.1 The bare encoding of the two legs

Label set `L=\mathrm{Chars}(N)\sqcup\{1\}`; degree atoms `e_1=(1,0)`, `e_2=(0,1)` in
`\mathrm{Deg}(\{\ast\},\{\ast\})\cong\mathbb{N}^2`; coefficients

```latex
a(\chi,e_1)=D_\chi,\qquad a(1,e_1)=1,\qquad
a(\chi,e_2)=\overline{P_\chi},\qquad a(1,e_2)=0,
```

zero elsewhere; trivial label view; all placements at the origin; score `0`.

### 3.2 The correlation as a single sector value

A one-label array with the single coefficient

```latex
\kappa=\varphi(N)\,T^\times(U,N)
```

at the degree `e_1+e_2`, zero elsewhere, trivial label view, origin placements, score `0`. Its
one-copy sector value at `e_1+e_2` is exactly `\varphi(N)T^\times(U,N)`. It is obtained from the
two-copy product of the bare encoding by a kernel transform (law 8) contracting the two label legs
along the diagonal `\chi\mapsto(\chi,\chi)` with the integral multiplier `\chi(-1)` and the degree
legs to `e_1+e_2`, with budget `\eta=0` and multiplier ring `ℤ`.

### 3.3 The `n`-copy form

For every `n`, the `n`-copy split-power form

```latex
\sum_{w} f(w)\prod_{k<n}\bigl(a(w_k)+t\,b(w_k)\bigr)\Big|_{t^1}
\;=\;n(n-1)\,\varphi(N)\,T^\times(U,N)
```

(for the sign probe `f` supported on tuples with exactly two equal character coordinates) is a
**signed sum of sector values** of the bare encoding at total degree `(n-1)e_1+e_2`, and is also a
single sector value of an explicit array obtained from the `n`-copy tensor power of the bare
encoding by a kernel transform.

All of these have trivial label view, origin placements and zero score.

---

## 4. What is already established — do not re-derive

**B1 — exact zero under the trivial valuation.** For an array with trivial label view, all
placements at the origin and zero score, every nonzero sector has cost `0` under the trivial
absolute value (the entry bound gives `\ge\log v(\text{entry})`, the atom view at the origin gives
`\le\log v(\text{entry})`, and both are `0`). Hence every nonzero sector has rate `0` and `P(a)=0`
(`-\infty` for the zero array). This holds for **every** price over the trivial valuation and for
**every** encoding of the shape above, including all of §3.

**B2 — the floor, for every absolute value.** For every `v`, every price `p` over `v`, every array
and every nonzero coefficient,

```latex
\log v\bigl(a(l,d)\bigr)+\sigma(d)\le P_p(a).
```

In particular a zero-score array with a coefficient equal to `1` has `P_p(a)\ge0`.

**B3 — a free score is not a contraction.** Replacing the score of the encoding of §3.2 by
`\sigma(d)=-\delta(d_1+d_2)` gives, for every price over the trivial valuation, `P=-2\delta`. So the
hypothesis "`P\le-\delta`" is satisfiable for free, for every `\delta>0` and every `N`; a solution
must justify the score (or the placement, or the label view) as a statement about the arithmetic.

**B4 — scale invariance under the trivial valuation.** Under the trivial valuation, for every
`c\ne0`,

```latex
P(\mathrm{scale}_c a)=P(a),
\qquad
S_{\mathrm{scale}_c a,n,d}=c^n\,S_{a,n,d}.
```

Hence on a class of encodings closed under nonzero scaling, no statement
"`P(a)\le-\delta\Rightarrow |S_{a,n,d}(z)|\le B`" can hold. And a statement of the literal form
"`P\le-\delta` implies `|T^\times(N)|\le\varepsilon N`" has a satisfiable hypothesis by B3, so it
implies the estimate for every `N` and is equivalent to it.

**B5 — the exact scaling law; magnitude-sensitive valuations do not help.** For **every** `v` and
every price `p` over `v`,

```latex
\mathrm{cost}(\mathrm{scale}_c a)=\log v(c^n)+\mathrm{cost}(a),\quad
\mathrm{rate}(\mathrm{scale}_c a)=\mathrm{rate}(a)+\log v(c),\quad
P(\mathrm{scale}_c a)=P(a)+\log v(c).
```

Consequently a price is scale-blind **exactly** when `v` is the trivial absolute value; and if some
`c_0` has `v(c_0)<1` and `|c_0|>1` (automatic for every `v` nontrivial on `ℚ`), scaling by `c_0^k`
drives the pressure to `-\infty` while the encoded magnitude grows like `|c_0|^{kn}`, so on a
scale-closed class no statement "`P\le-\delta` implies `|S|\le B`" holds — with **no** free score
choice. A contraction obtained by rescaling the coefficients is worthless. The only escape is a
**normalization**: a class in which the encoded sector value is fixed exactly is not scale-closed.

**B6 — the Archimedean candidate is not a candidate.** Nonarchimedeanness is part of the price
data, so there is no price over the complex modulus.

**B7 — the exact pressure of the correlation encoding.** For the array of §3.2, for **every** `v`
and **every** price `p` over `v`, every nonzero `n`-copy sector has cost `log v(κ^n)` and rate
`log v(κ)`, so, when `T^\times(U,N)\neq0`,

```latex
P_p(\text{\S3.2 array})=\log v\bigl(\varphi(N)\,T^\times(U,N)\bigr).
```

Therefore, for that array, `P_p\le-\delta` is **equivalent** to
`v(\varphi(N)T^\times(U,N))\le e^{-\delta}` — a valuation statement about the correlation, not an
Archimedean one. Under the trivial valuation the pressure is exactly `0`.

**B8 — a scoped no-go for separate prime outputs.** Define, for primes `q,s<N`,

```latex
C_N(q,s)=\varphi(N)\!\!\sum_{\substack{\alpha,\beta\ge1,\ m>U,\ q^{\alpha}>U\\
m q^{\alpha}+s^{\beta}=N,\ 2m q^{\alpha}<N,\ (s^{\beta},N)=1}} a_m ,
\qquad
W_N(q,s)=(\log q)(\log s)\,C_N(q,s),
```

so `\sum_{q,s}W_N(q,s)=\varphi(N)T^\times(N)` exactly. Consider certificates in which the two prime
bases `q,s` are separately readable at two sites `y,x` at distance `D_N\ge d_0>0`, and the matrix
`W_N(q,s)` is recoverable from `k_N` copies of the array by a sum of `J` pure local kernels of
bounded degree support, at cost `B_N=D\log\sum_j e^{h_j/D}` with
`h_j=\max[\log v(G_j(z,q,s))-\sigma(d(z))]`, subject to
`k_NA_N^*+B_N\le(4/5-\varepsilon)D_N\log N` for some `0<\varepsilon\le4/5` and some finite baseline
`A_N^*`, and to `-\log v_N(\ell)\le c_0` on the rational primes (which every fixed `v` satisfies).
Then, along an unbounded sequence of even `N`,

```latex
k_N\,P(b_N)+B_N\;\ge\;\Bigl(\tfrac45-o(1)\Bigr)D_N\log N,
```

and quantitatively `P(b_N)-A_N^*\ge \varepsilon D_NL/(2k_N)>0` once `L\ge(6K_0/\varepsilon)^2`, with
`K_0=16+182c_0/d_0`. The class is not vacuous (an example with `k=J=1`, `B=0` attains
`\limsup P/(D\log N)=4/5`), so the exponent is optimal for the class. The diagonal comes from
`N=rq+s` with `r` just above the cutoff: for every prime `r\ge2^{16}` (`X=r^5`, `L=\log X`,
`u=\lceil8\log_2L\rceil`) some even `X/(32L)<N<X` has `C_N` containing `-\varphi(N)I_R` with
`R\ge X^{4/5}/(2^{13}L^3)` and `\nu_\ell(\varphi(N))\le u(u+1)` for every prime `\ell`.
**Three escape hatches remain open**: (H1) encodings that sum the prime indices before they can be
recovered separately; (H2) shrinking `D_N`; (H3) recovery cost `B_N\ge(4/5)D_N\log N`.

**B9 — what a price cannot do.** Prices bound magnitudes and are blind to signs; there is no
integrality, house or algebraicity hypothesis anywhere; no price over an Archimedean absolute value
exists.

**B10 — surrounding obstructions.**

* An abstract "gain + bridge + budget" interface of the usual height type is **equivalent** to the
  open estimate.
* The exact pointwise gain proposition is **false** at `N=24`
  (`|T(24)|=2(\log2)^2\approx0.9609>3/4`, while the corresponding fixed height is
  `\approx0.6533<3/4`).
* In the "certificate" formulation the gain is a size comparison which at the natural degree
  `N^{4/5}` is a **power saving** — strictly stronger than `o(N)`.
* Any requirement that `T^\times(N)` be algebraic is at Schanuel level.
* A Galois-invariant (transport-invariant) predicate on the weight class is obstructed, conditional
  on algebraic independence of the logarithms of the primes; a predicate stable under sparse
  rational changes of the prime weights is obstructed unconditionally.
* The one-dimensional "wire geometry" conditions do not imply the estimate: a tuple satisfying all
  of them in limiting form has `|T^\times(20)|=2.6344>2=\varepsilon N`.
* Any divisibility-plus-size argument must keep the two budgets on **two different objects**.

---

## 5. The three criteria, in their sharp form

### 5.1 (C1) as three sub-questions

By B7, for the natural encoding of §3.2 a contraction is *equivalent* to an arithmetic statement.
So (C1) splits into:

* **(C1-a) `v`-adic smallness of the correlation.** Does there exist a nontrivial nonarchimedean
  absolute value `v` on the coefficient field (possibly depending on `N`), a price over `v`, and
  `\delta>0`, such that, for `T^\times(U,N)\neq0`,

  ```latex
  v\bigl(\varphi(N)\,T^\times(U,N)\bigr)\le e^{-\delta}
  \qquad\text{for all sufficiently large even }N?
  ```

  Note that the coefficients contain `\Lambda(r)=\log r`, which is transcendental, so no canonical
  `v` sees them; a "prime-power repair" (keeping the logarithmic weights outside the coordinates,
  replacing `D_\chi,P_\chi` by algebraic-integer sums `A_\chi(r),B_\chi(s)`) changes what is being
  measured and requires a compatible polarization to reinsert the weights.

* **(C1-b) A justified law application.** Is there an application of law 6, 7, 8 or 12 whose
  multiplier or kernel is *forced by the arithmetic* — an integral multiplier such as `\chi(-1)`, a
  diagonal contraction of label legs, or a degree contraction dictated by the additive constraint
  `s+mn=N` — and whose score inequality holds with `\eta<0` as a **true statement at `N`**? The gain
  must be a statement about `T^\times(N)`, not a choice of the encoding's own data (B3).

* **(C1-c) A different encoding.** Is there an encoding with nontrivial placements, a nontrivial
  label view, or a different array whose pressure is computable and negative for a justified reason?
  Note that B8 kills the separate-prime-output family, and that the wire law — the only exact
  evaluation — gives a nonnegative value.

### 5.2 (C2) and the non-vacuity test for `H`

A conditional reduction "if `H` then `P\le-\delta`" is worth something only if `H` satisfies all of:

* **(N1)** `H` is not freely satisfiable by a choice of the encoding's own data (score, placements,
  label view). Otherwise it carries no information (B3).
* **(N2)** `H` is not equivalent to the estimate: a hypothesis that implies the estimate for every
  `N` is the estimate (B4).
* **(N3)** `H` is strictly weaker than the target, and is itself true at `N` or is proved.
* **(N4)** `H` is not invariant under the coefficient rescalings of B5; otherwise the corresponding
  bridge is impossible on a scale-closed class.
* **(N5)** `H` is uniform in `N` in the sense of the node (all sufficiently large even `N`), with
  the thresholds of the counting half (§2.5) controlled.

### 5.3 (C3) and the escape hatches

A complete (C3) must cover **every** legitimate encoding — every array whose sector value, signed
sector sum or split-power form equals `\varphi(N)T^\times(N)` (or a nonzero multiple of it) — and
every price over every nonarchimedean `v`. In particular it must either close or prove to be genuine
escapes the three hatches of B8:

* **(H1)** encodings that sum the prime indices before they can be recovered separately — in
  particular the encodings of §3, whose labels are characters, so that after the character legs are
  contracted the prime-pair matrix is no longer locally recoverable;
* **(H2)** site distances `D_N` shrinking with `N`;
* **(H3)** recovery costs `B_N\ge(4/5)D_N\log N`, i.e. a score or valuation budget of that size.

A no-go stated only for a class of certificates does not close the node; it closes a route.

---

## 6. The deliverable

Deliver exactly one decisive theorem `(T)` in one of the shapes of §0, together with:

* **(V)** the verdict table, one row per criterion (C1), (C2), (C3), each row being "delivered",
  "refuted", or "reduced to ⟨explicit obligation⟩", each verdict justified by a corollary of `(T)`;
* **(P)** the explicit list of what remains open; a partial result must be reported as partial,
  naming the criterion it partially settles, the exact class it covers, and the remaining obligation.

**Depth over coverage.** One deep theorem is worth more than three shallow attempts. Do not pad.

---

## 7. Hygiene and acceptance

* **The price must exist or be constructed.** If a statement quantifies over prices, either
  instantiate one or say explicitly that the statement is conditional on its existence.
* **No hidden choice that changes the mathematics.** A score chosen so that the score inequality
  holds by definition does not count as a contraction (B3); a contraction obtained by rescaling the
  coefficients does not count either (B5).
* **Uniformity in `N`** must be accounted for explicitly, including the eventual thresholds of the
  counting half.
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
| `D_\chi`, `P_\chi` | character sums of §1.1 |
| `v` | nonarchimedean absolute value on the coefficient field `K` |
| `w(S)` | Gaussian mean width of a finite site set |
| `\operatorname{soft}` | LogSumExp direct-sum aggregation at width `w` |
| `a(l,d)`, `\sigma(d)` | coefficient and score of a graded array |
| `S_{a,n,d}` | sector tensor at `n` copies and total degree `d` |
| `\mathrm{cost}`, `\mathrm{rate}`, `P` | price of a sector, `(cost+score)/n`, supremum of rates over nonzero sectors |
| `e_1=(1,0)`, `e_2=(0,1)` | the two degree atoms (base side, direction side) |
| `\mathrm{scale}_c a` | the array with all coefficients multiplied by `c` |
| `C_N`, `W_N` | the integer matrix of prime-pair contributions and its logarithm-weighted version |
| `B_N` | cost of recovering the matrix `W_N` from the encoding |
