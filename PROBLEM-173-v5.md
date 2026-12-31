# Item 173 (fifth round) — the fixed normalized encoding: the remaining shapes

**Status:** open. **Difficulty (remaining effort):** ~1.4, on a scale where 1.0 is the reference
"hard unstarted synthetic construction", ~1.2–1.5 is a harder analytic core / decisive gain, and closed
nodes are 0.

This document is self-contained: nothing outside it is needed. It states the arithmetic target, the
calculus in compressed form, **the fixed encoding and its pressure statement**, what is already
established for that encoding, the general obstructions, the problem itself, the admissible inputs, the
deliverable and the hygiene conditions. All formulas are in plain mathematics; no external references
are needed.

Four rounds of this problem have now been answered, each with a no-go for a clearly delimited class of
comparisons. The first round established a parity obstruction for a class of uniform tests (§4.5) and,
as a by-product, an almost-all estimate for `T^\times(N)` with a logarithmic saving (§4.6). The second
round established a divisor-index threshold: with the free index set `\mathcal D_0` of §4.7, at most
`X^{2/5-\delta}` additional indices and at most `XL^{-K}` exactly read labels, the tested sector is
still at least `cN`, while with all indices through `U^2` its variation is `O(NL^{2-A})` (§4.7, §4.8).
The third round established a polynomial-extraction threshold on the actual all-ones input: a
certificate that writes the sector as a formal identity in the prime-logarithm variables, extracts `g`
homogeneous factors and a rank-`R` separated part, and pays for the remainder by a projective tensor
norm, has remainder charge at least `c_\delta N` whenever `g+s_h(R)\le(1-\delta)D_N`, with
`D_N=\pi(N/(2U))\sim\frac58 N^{4/5}/\log N`, and an exact identity with zero remainder exists at the
threshold (§4.9). The fourth round established an adaptive-approximation threshold on the actual
all-ones input: a certificate that writes the sector as `S^t=P_*+A` with a rank-`R` correction and
evaluates `\Phi(\mathbf1,\mathbf1)=P(\mathbf1,\mathbf1)^j` through a two-party protocol with `g` real
messages and `b` bits has an error charge at least
`c_\delta N\rho^{2/t}2^{-b/[h(k-\mathbf1_{j>1})]}` whenever `k=m-R-g\ge\delta m`, while at one copy
`D_N` exact transmissions give zero error, so the one-copy threshold is asymptotically sharp for the
approximation (§4.10). All of these results are recorded in §4 and are to be treated as given; none of
them resolves the problem.

This round asks for exactly the shapes that remain, and for nothing else: a conditional reduction whose
premise lies outside the four closed classes and satisfies N1–N5; a bridge tied to the normalized
encoding that is neither a multiplier-class comparison, nor a certificate of the form of §4.9 below its
threshold, nor a separated approximation whose error is charged as in §4.10; or a no-go for a further
specified class, with the class's interface stated. A no-go for a further class adds a fifth closed
subclass and does not close the node; §0 states which outcomes close it.

Changes from the fourth-round statement (`PROBLEM-173-v4.md`):

* §4 gains the fourth-round result as §4.10.
* §5 gains **O14**, the adaptive-approximation threshold.
* §6.2(6) records the fourth closed subclass, and §6.3 records that the limit the third and fourth
  rounds found on unrestricted no-gos is unchanged and now has a second witness.
* §6.4 records that the third- and fourth-round corollaries cover auxiliary premises of their
  certificate classes.
* §7 keeps N1–N5 as written and records the fourth closed class in the paragraph on auxiliary premises.
* §9 gains the fourth-round notation.

---

## 0. What is being asked, and what counts as a solution

The route to the target estimate is a chain

* **(E) encoding** — the correlation is a sector quantity of a graded array. **Available (§3).**
* **(C) contraction** — a strictly contracting comparison in the sector calculus. **Available, for the
  encoding of §3 (§3.3).**
* **(M) magnitude bridge** — a theorem converting the pressure statement of (C) into a bound on the
  size of the correlation. **This is the present problem, for the fixed encoding of §3.**
* **(A) non-unit error** — a secondary error term. **Available (§1).**

This document fixes the encoding: the normalized array of §3, whose one-copy sector sum at the degree
`e_B` is exactly `\varphi(N)T^\times(N)` and whose pressure is `P_p(b)=\log(\lVert F_B\rVert_2/\lVert F\rVert_2)\le-\log 2`.
Nothing about the encoding, the score, the price or the normalization may be changed. The problem is to
convert *that* statement into the estimate, or to prove that no such conversion exists.

### The two resolutions

* **(P) Positive resolution.** A theorem that converts the pressure statement of §3.3 into
  `|T^\times(N)|\le\varepsilon N` for every `\varepsilon>0` and all sufficiently large even `N` (or
  directly into `|T(N)|\le\varepsilon N`), uniformly in `N`, with content **beyond the pressure
  alone**.
* **(N) Negative resolution.** A theorem that no bridge exists for this fixed normalized interface —
  not merely another named majorant class, but a statement covering the admissible inputs of §6.2 (or
  a clearly delimited sub-class with its interface stated). The three sub-classes of §6.2(6) defined in
  §4.5, §4.7 and §4.9 are already closed and need not be covered again. A no-go in this round must
  reach beyond the comparison requirements of §4.7 and §4.9, and must state the interface of any
  arithmetic data used outside them (§6.3). A no-go for a further specified class is acceptable as a
  partial result and does not close the node.

A negative resolution here does **not** close the magnitude problem as a whole: other representations
of the correlation, other encodings and other cancellation rules remain open elsewhere. A positive
resolution here, with all dependencies discharged, closes it.

### The deliverable

```text
(T)  Exactly one decisive theorem, of one of the following shapes.

     (T-bridge)  The positive resolution of §0 (P). The bridge must name the information that
                 distinguishes the all-ones input from the two witnesses of §4.7, and that
                 information must not be `T^×(N)` or an equivalent (§6.4). A bridge whose final
                 comparison is required to hold throughout a multiplier class of §4.5 or §4.7 is
                 already refuted, and so is a certificate of the form (2)–(3) of §4.9 with
                 `g+s_h(R)\le(1-\delta)D_N`, and so is a separated approximation whose error is
                 charged as in (6)–(8) of §4.10 with `k\ge\delta m`.
     (T-cond)    A conditional reduction "if H then |T^×(N)| ≤ ε·N", with H explicit, checkable,
                 strictly weaker than the target, and satisfying the non-vacuity conditions
                 N1–N5 of §7. `H` must not be shared across the admitted multipliers of §4.7, and
                 must not be a hypothesis about a certificate class of §4.9 or of §4.10: all three
                 cases are already covered by the second-, third- and fourth-round corollaries.
     (T-nogo)    The negative resolution of §0 (N).

(V)  A verdict table with one row per route (construction / conditional reduction / no-go), each
     row being "delivered", "refuted", or "reduced to <explicit obligation>", each verdict justified
     by a corollary of (T).

(P)  An explicit list of what remains open. A partial result is acceptable, but it must be
     reported as partial: name the route it partially settles, the exact class it covers, and the
     remaining obligation.
```

**Which outcomes close the node.** `(T-bridge)` and `(T-cond)` close it positively. `(T-nogo)` closes
it negatively only if it covers the unrestricted inputs of §6.2, with the interface of the arithmetic
data used outside the comparison requirements of §4.7, §4.9 and §4.10 stated. A no-go for a further
specified class adds a fifth closed subclass and leaves the node open. The third and fourth rounds
record that the allowed data determine the scalar to arbitrary precision, so a lower bound for all
sound numerical upper bounds would have to address the actual size of `T^\times(N)` (§6.3).

**Depth over coverage.** One deep theorem is worth more than several shallow attempts.

---

## 1. The arithmetic target

For an even integer `N\ge4`, put

```latex
U=\lfloor N^{1/5}\rfloor,\qquad
a_m=\sum_{\substack{d\mid m\\ d>U}}\mu(d),
```

where `μ` is the Möbius function, and let `Λ` be the von Mangoldt function. The **Type-II sum** is

```latex
T(N)=\sum_{\substack{m,n>U\\ 2mn<N}} a_m\,\Lambda(n)\,\Lambda(N-mn).
```

The goal of the whole programme is `T(N)=o(N)` along even `N`. Writing `T(N)=T^\times(N)+R_N`, where
`T^\times(N)` keeps only the pairs with `\gcd(N-mn,N)=1`, a bound of the shape
`|R_N|\le\tfrac{2}{\log 2}\sqrt{N}\,(\log N)^3` is available, so `|R_N|=o(N)` and the target is
equivalent to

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

### 1.2 The two-leg form

On

```latex
\Omega=\{1\le k<N/2:\ (k,N)=1\}
```

define

```latex
F(k)=\sum_{\substack{mn=k\\ m,n>U}} a_m\,\Lambda(n),
\qquad
G(k)=\Lambda(N-k),
\qquad
B=\operatorname{supp}G,
\qquad
x_k=F(k)\,G(k).
```

Then

```latex
T^\times(N)=\langle F,G\rangle=\sum_{k\in B}x_k .
```

Write `\ell=\log N` and, for `A\subseteq\Omega`, `F_A=\mathbf 1_A F`.

### 1.3 Difficulty calibration

Numerically `|T(N)|/N` shows no visible decay at accessible `N`:

| `N` | 100 | 2000 | 8000 | 20000 | 50000 | 10⁵ | 2·10⁵ | 5·10⁵ | 10⁶ |
|---|---|---|---|---|---|---|---|---|---|
| `T(N)/N` | −0.53 | −0.72 | −1.02 | −0.68 | −0.90 | −0.95 | −0.69 | −0.45 | −0.50 |

So the estimate demands cancellation of a term of size `N`. (Numerical observation, not a proof.)

---

## 2. The sector calculus (compressed)

Everything in this section is already proved and may be used freely.

### 2.1 Sites, layouts, views, purity

The **site set** is the Euclidean plane `S=\mathbb{R}^2`. A **layout** `L` on a finite index set `X`
is a family of equivalence relations `(\sim^L_s)_{s\in S}` on `X` which separates points and has the
gluing property, so that `X` is a product of the local quotients at the sites. A **view** `V` on `X`
is the same kind of family, required only to have finitely many nontrivial sites; `V\le W` means
`W.\mathrm{rel}_s(x,y)\Rightarrow V.\mathrm{rel}_s(x,y)`; `⊥` is "no information";
`atom(s,X)` is "the whole datum at site `s`"; the **center** `V.\mathrm{center}=V\sqcup atom(0,X)`.
A function is **available at `s`** if it is constant on the `\sim^V_s`-classes; a tensor is **pure**
over `V` if it is a finite product of factors each available at some site, times a constant.

For a finite nonempty `S\subset\mathbb{R}^2`, the **Gaussian mean width** is

```latex
w(S)=\sqrt{2\pi}\;\mathbb{E}_{g\sim N(0,I)}\Bigl[\max_{x\in S}\langle g,x\rangle\Bigr],
\qquad w(\varnothing)=0,
```

so `w(\{s\})=0`.

### 2.2 Prices

Fix a field `K` and a **nonarchimedean** absolute value `v:K\to\mathbb{R}_{\ge0}`
(nonarchimedeanness is part of the price data, so no price exists over the complex modulus). A
**price** `p` assigns to every layout `L` and tensor `T:X\to K` a value
`\mathrm{val}(L,T)\in\mathbb{R}\cup\{-\infty\}` with

1. **zero:** `\mathrm{val}(L,T)=-\infty\iff T=0`;
2. **tensor:** `\mathrm{val}(L_1\otimes L_2,T\otimes U)=\mathrm{val}(L_1,T)+\mathrm{val}(L_2,U)`;
3. **scalar:** `\mathrm{val}(L,cT)=\log v(c)+\mathrm{val}(L,T)`, with `\log 0=-\infty`;
4. **kernel monotonicity:** if `U(y)=\sum_x T(x)f(x,y)` with `f` pure over `L\otimes M` and
   `v(f)\le1` entrywise, then `\mathrm{val}(M,U)\le\mathrm{val}(L,T)`;
5. **direct sum:** for a nonempty finite site set `s`, a layout supported in `s` and a block
   decomposition `(T_i)`,

   ```latex
   \mathrm{val}\Bigl(L,\sum_i T_i\Bigr)=\operatorname{soft}\bigl(w(s),(\mathrm{val}(L,T_i))_i\bigr),
   ```

   where `\operatorname{soft}(w,c)=\max_i c_i` for `w=0` and
   `\operatorname{soft}(w,c)=w\log\sum_i e^{c_i/w}` for `w>0`.

Prices are used through views: `\mathrm{cost}(V,T)` is the price of the expansion of `T` over the
layout of `V`. Consequences: the **entry bound** `\log v(T(x))\le\mathrm{cost}(V,T)` when `V`
separates; `\mathrm{cost}(V,cT)=\log v(c)+\mathrm{cost}(V,T)`;
`\mathrm{cost}(atom(s,X),T)=\log v(T(x))` at a largest entry; under the trivial absolute value
`\mathrm{cost}(V,T)\ge0` for nonzero `T`; and for any finite family `(T_j)` supported in `s` there is
`i` with `\mathrm{cost}(V,\sum_j T_j)\le\mathrm{cost}(V,T_i)+w(s)\log(\#\{j\})`.

### 2.3 Graded arrays, sectors, cost, rate, pressure

A **graded array** `a` over `K` consists of a finite label set `L` with a label view; finite row-leg
and tap-leg sets `X`, `I` with placements `\mathrm{row}:X\to\mathbb{R}^2`,
`\mathrm{tap}:I\to\mathbb{R}^2`; an additive **score**
`\sigma:\mathrm{Deg}(X,I)\to\mathbb{R}`, where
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
nonzero sector, `\mathrm{cost}(n,d)=n\cdot\mathrm{rate}(n,d)-\sigma(d)`. Pressure is a supremum over
*all* copy numbers and *all* total degrees with a nonzero sector.

### 2.4 The laws (all discharged)

Write `P(a)` for the pressure of `a` with respect to a fixed price. The available comparisons are:
**product** (`P(a\otimes b)=P(a)+P(b)`); **finite** (with no degree legs, pressure is the price of
the coefficient tensor in the centered label view); **reindex**; **label** (weakening the label view
cannot increase pressure); **face**; **diagonal**, **kernel**, **kernel with a copy leg** and **degree
contraction**, each of the shape

```latex
\sigma_b(e)+\log v(\text{multiplier})\le \sigma_a(d)+\eta
\quad\Longrightarrow\quad
P(b)\le P(a)+\eta ;
```

**convex** (joint convexity in placements and scores); **translate**; and **wire**, the only exact
evaluation, whose value is **nonnegative**.

### 2.5 The counting / budget half

For a transform from `a` to `b` with budget `\eta` and a nonzero output sector `(n,e)`, there is a
constant `w` such that for every `m\ge1` and every finite set `t` of source degrees containing all
contributing ones, some `d\in t` has

```latex
\mathrm{rate}_b(n,e)-\eta-w\,\frac{\log|t|}{mn}\le \mathrm{rate}_a(mn,d);
```

contributing source degrees are bounded by `(mn)\cdot D` for a fixed `D`;
`\log\bigl|\{d'\le n\cdot d\}\bigr|/n\to0`; and `S_{a,n,e}\ne0` implies
`\mathrm{rate}_a(n,e)\le\mathrm{rate}_a(mn,me)`. So the price of blocking a transform is `o(1)` per
copy.

### 2.6 What the calculus does *not* provide

No theorem converts a pressure inequality into an inequality for a complex absolute value or a real
signed sum; the only entrywise statement is the entry bound, for a nonarchimedean `v`. There is no
integrality, house or algebraicity requirement anywhere. Prices are subadditive and monotone: they
bound magnitudes and are blind to signs. **This is the structural reason the present problem is
hard.**

---

## 3. The fixed encoding

### 3.1 The array, the kernel, the output

Labels are `(k,h)\in\Omega^2`; there is one row leg per nonempty `A\subseteq\Omega`, with unit
degree `e_A`; no taps; trivial label view; origin placements. The source array `a` and the output
array `b` have coefficients

```latex
a\bigl((k,h),e_\Omega\bigr)=\varphi(N)\,F(k)\,G(h),
\qquad
b\bigl((k,h),e_A\bigr)=\varphi(N)\,F(k)\,G(h)\,\mathbf 1_{k=h\in A}
\quad(\varnothing\ne A\subseteq B),
```

zero elsewhere. The transform is the `\mathbb{Z}`-valued kernel

```latex
K\bigl((k,h),d,e\bigr)=\mathbf 1_{d=e_\Omega}
\sum_{\varnothing\ne A\subseteq B}\mathbf 1_{e=e_A}\,\mathbf 1_{k=h\in A}.
```

The kernel is pure: the label view is trivial and all placements are at the origin, so the label and
both degrees are visible at the origin.

### 3.2 The score

The **score is the same additive function on both arrays**, namely

```latex
\sigma(e_A)=\log\frac{\|F_A\|_2}{\|F\|_2},
```

extended additively, with `\sigma(e_A)=0` when `F_A=0`. This is the *sharp relative norm* of a
linear functional on the support `A`,

```latex
e^{\sigma(e_A)}
=\frac{\sup_{\|h\|_2\le1,\ \operatorname{supp}h\subseteq A}|\langle F,h\rangle|}
       {\sup_{\|h\|_2\le1}|\langle F,h\rangle|}
=\frac{\|F_A\|_2}{\|F\|_2},
```

so it is determined by `F` alone — not by `G`, not by `T^\times(N)`, and not by the desired gain.

### 3.3 The pressure statement and its arithmetic input

For **one fixed price `p` over the trivial absolute value**, and for every even `N` with
`\ell=\log N\ge10^{40}`,

```latex
P_p(a)=0,
\qquad
P_p(b)=\log\frac{\|F_B\|_2}{\|F\|_2}\;\le\;-\log 2 ,
```

and the one-copy sector sum of `b` at `e_B` is exactly `\varphi(N)T^\times(N)`. The upper bound is
the kernel law with `\eta=\log(\lVert F_B\rVert_2/\lVert F\rVert_2)`; the matching lower bound is the
floor `\log v(\text{coefficient})+\sigma(d)\le P` at `e_B`; the counting charge is zero because the
only contributing source total is `mn\,e_\Omega`.

The arithmetic input is the sieve theorem

```latex
\frac{\|F_B\|_2^2}{\|F\|_2^2}\;\le\;10^{15}\,\frac{(\log\ell)^2}{\ell}.
```

Numerically `\|F_B\|_2^2/\|F\|_2^2=0.304,\,0.237,\,0.180,\,0.161` at `N=10^3,10^4,10^5,10^6`.

### 3.4 The bridge this encoding already supplies, and why it is insufficient

The pressure statement gives, by Cauchy–Schwarz on the support of `G`,

```latex
|T^\times(N)|
=\Bigl|\sum_{k\in B}x_k\Bigr|
\;\le\;\|F_B\|_2\,\|G\|_2
\;=\;e^{P_p(b)}\,\|F\|_2\,\|G\|_2 .
```

So the contraction is a genuine improvement factor
`e^{P_p(b)}=\lVert F_B\rVert_2/\lVert F\rVert_2\to0`. But the baseline satisfies

```latex
\|F\|_2\,\|G\|_2\;\ge\;\frac{N\ell}{400},
```

so the resulting bound is **larger than `N`**. The contraction measures how much support the diagonal
discards; it gives no control on the signs of the surviving terms.

---

## 4. What is already established for this encoding — do not re-derive

### 4.1 The surviving norm and the compatible signed blocks

For `h\ge1`, words `z\in B^h`, `x(z)=\prod_i x_{z_i}`, call two indices **compatible** if
`|k-j|\le10^{-12}\ell` or `s_N(k)=s_N(j)` with `s_N(k)=\prod_{p\le U}p^{v_p(k)}`, and two words
compatible if a permutation pairs their coordinates compatibly. A **splitting** is a family of weights
`w_c(z)\ge0`, `\sum_c w_c(z)=1`, such that whenever `w_c(z)w_c(z')>0` and `x(z)x(z')<0` the words are
compatible; put

```latex
D_h(w)=\left(\sum_c\left|\sum_{z\in B^h}w_c(z)x(z)\right|\right)^{1/h}.
```

> **Theorem (D1).** For every real `X` with `L=\log X\ge10^{40}`, at least `10^{-20}X` even integers
> `X<N\le2X` satisfy, simultaneously for every `h\ge1` and every splitting,
>
> ```latex
> \|F_B\|_2\|G\|_2\;\ge\;10^{-7}N\ell^{3/5},
> \qquad
> D_h(w)\;\ge\;10^{-12}N\ell^{1/5}.
> ```

### 4.2 The sparse local signed majorization

Put `\lambda=1/\log2`, `\delta=1-\lambda+\lambda\log\lambda`,
`H(u)=u^{1+\delta}/(\log u)^{30}`, `J(u)=u^\delta/(\log u)^{35}` and `A=\log L\ge10^6`.

Two words of opposite product sign may cancel if **one** letter of one is joined to **one** letter of
the other; positions need not agree and every other letter is unrestricted. Letters are joined if they
lie in the same connected component of a graph `G`, or have the same `s_N`. The graph `G` joins
distinct `k,j` when `|k-j|\le H(\ell)`, or their ranks in `B` differ by at most `J(\ell)`, and it may
be enlarged by any graph of maximum degree at most `L/A^{12}` and by any list of at most `H(L)` triples
`(a,b,t)` giving edges when `bj=ak+t` and `\operatorname{rad}\gcd(ak,|t|)\le L^2`. Components are taken
before adding the small-prime relation.

Let `V_h(\tau)` be the minimum unmatched mass when at most `\tau\ge0` units may be paired without
permission.

> **Theorem (D2).** For every fixed choice of the extra relations, at least `10^{-20}X` even
> `N\in(X,2X]` satisfy, simultaneously for every `h\ge1` and every `\tau\ge0`,
>
> ```latex
> V_h(\tau)+\tau\;\ge\;\bigl(10^{-12}N\ell^{1/5}\bigr)^h .
> ```
>
> Moreover `\inf_{h\ge1}V_h(0)^{1/h}=\max\{|T^\times(N)|,M\}`, where `M` is the total mass of the
> letters with no incident edge, and the exact tradeoff is
> `V_h(\tau)=\max\{|T^\times(N)|^h,\ R_h-2\tau\}` with
> `R_h=2\max_{D\perp F}\{p_h^+(D)+p_h^-(F)\}-B_0^h`.

Consequently the majorant optimized over splittings, copy numbers and an exceptional-pairing budget is
`\ge10^{-12}N\ell^{1/5}\ge10^{-4}N` on those targets, hence not `o(N)`; and a splitting achieving
`D_h\le\varepsilon N` must use at least
`\tau\ge(10^{-12}N\ell^{1/5})^h-(\varepsilon N)^h` of unpermitted pairings.

### 4.3 The witness set and the balance

For each exhibited target `N` there is `W_N\subseteq B` with
`|W_N|\ge10^{-11}N\ell^{-9/5}`, every `k\in W_N` of the form `k=mq` with `q>U` and `r=N-k` prime,
`s_N(k)=m` squarefree, `m>U`, `a_m=-1`, `\log q,\log r\ge\ell/2`, and isolation
`B\cap[k-10^{-12}\ell,k+10^{-12}\ell]=\{k\}`. Hence `x_k=-(\log q)(\log r)<0`, and every `j\in B` with
`s_N(j)=m` also has `x_j\le0`. Writing

```latex
A_N:=\sum_{k\in W_N}|x_k|\;\ge\;10^{-12}N\ell^{1/5},
\qquad
S_N:=\sum_{j\in B\setminus W_N}x_j,
```

one has `T^\times(N)=S_N-A_N`, so the estimate is **equivalent** to

```latex
S_N=A_N+o(N)\qquad\text{uniformly in the dyadic interval}.
```

**This condition is not an admissible hypothesis**: it is the estimate itself (§7, N2).

### 4.4 What these results do not cover

* Other representations of the correlation. The character form
  `\sum_\chi\chi(-1)D_\chi\overline{P_\chi}` and the `n`-copy split-power form are not covered by
  either theorem; a bridge could majorize one of those instead. (That is a different problem; here
  the encoding is fixed.)
* Non-sparse relations (degree `\gg\log X`), target-dependent edges, and connected components taken
  after adding the small-prime relation.
* The exceptional-pairing budget, which is priced rather than forbidden.
* Any argument that is not a block majorization of the `x_k`-sum.

The results established in the first four rounds are recorded in §4.5–§4.10.

### 4.5 The parity obstruction for uniform test classes (first round)

The first round refuted a subclass of the admissible inputs of §6.2(6). The class is defined by
uniformity conditions on an auxiliary test that multiplies the fixed sector.

Write `F(k)=(\mu_{>U}*\mathbf 1*\Lambda_{>U})(k)`, which is the `F` of §1.2, and for
`u:B^h\to\mathbb R` put

```latex
\mathcal L_h(u)=\sum_{z\in B^h}u(z)\prod_{i=1}^h x_{z_i},
\qquad
\mathcal L_h(1)=\bigl(T^\times(N)\bigr)^h .
```

This pairs `u` with the fixed sector of the array `b` at `h\,e_B`, divided by `\varphi(N)^h`. All array
entries, scores, placements and the price stay fixed.

Fix `0<\eta<1`, integers `s\ge2`, `C\ge1`, and reals `A>2`, `H>0`. Take `X<N\le2X` and `L=\log X`.
The class `\mathcal V_{N,h}` consists of the functions `v:B^h\to\mathbb R` with `|v|\le1`, with
`v(z)=0` whenever some `p_{z_i}=N-z_i` is a proper prime power, and satisfying the following two
conditions.

**Moment conditions.** Write `M=\lceil L^C\rceil`, `p_k=N-k`, and cut `(N/2,N]` into `M` right-closed
intervals `I_j` by dividing `y(p)=\log(2p/N)/\log 2` into equal parts. For every coordinate, with the
other labels fixed,

```latex
\sum_{\substack{k\in B,\ p_k\in I_j\\ k\equiv a\!\!\!\pmod q}}
v(\ldots,k,\ldots)\,G(k)^b=0
\qquad
(q\le M,\ a\bmod q,\ 1\le j\le M,\ 0\le b\le C).
\tag{1}
```

**Divisor-slice Gowers conditions.** Put `D=\lfloor X\exp(-L^\eta)\rfloor` and `Y_d=\lfloor X/d\rfloor`.
For each `d\le D`, fix in advance a list of at most `M` functions
`\psi:[1,2X]\cap\mathbb Z\to\mathbb C`, including `1`, with `|\psi|\le M`; the lists may depend on `X`
and `d`, but not on `N`. For a box `\mathcal B=\prod_{i=1}^m[1,Y_i]\cap\mathbb Z^m`, with `f`
extended by zero,

```latex
\|f\|_{s,\mathcal B}^{2^s}
=
|\mathcal B|^{-s-1}
\sum_{t,h_1,\ldots,h_s\in\mathbb Z^m}
\prod_{\omega\in\{0,1\}^s}
\mathcal C^{|\omega|}f(t+\omega\cdot h),
\tag{2}
```

where `\mathcal C` conjugates. For every nonempty `J\subseteq[h]`, with the remaining labels fixed
arbitrarily and `\mathbf d=(d_i)_{i\in J}`, set
`\mathcal B_{\mathbf d}=\prod_{i\in J}[1,Y_{d_i}]\cap\mathbb Z^J`, put `z_i=d_it_i` on `J`, and let

```latex
f_{\mathbf d,\psi}(\mathbf t)
=
v(z)\prod_{i\in J}G(d_it_i)\,\psi_i(N-d_it_i),
```

extended by zero unless every `z_i` lies in `B`. The condition is, on every such slice,

```latex
\mathcal D_J(v)
:=
\sum_{\mathbf d\in[1,D]^J}
|\mathcal B_{\mathbf d}|
\Bigl(\prod_{i\in J}\tau(d_i)^C\Bigr)
\max_{\psi_i\ \mathrm{on\ the\ list}\ d_i}
\|f_{\mathbf d,\psi}\|_{s,\mathcal B_{\mathbf d}}
\;\le\;
\bigl(NL^{-A}\bigr)^{|J|}.
\tag{3}
```

The slices and the choices within the lists may depend on `N`. For every fixed `\delta>0`, eventually
`D>N^{1-\delta}`. The norm (2) controls joint polynomial phases of degree `<s` with unrestricted real
coefficients.

> **Theorem (first round, T-nogo).** With
>
> ```latex
> \mathcal R_{N,h}(\kappa)
> =
> \sup_{v\in\mathcal V_{N,h}}
> \bigl|\mathcal L_h(1+\kappa v)\bigr|^{1/h},
> \qquad
> \mathfrak S(N)
> =
> 2\prod_{p>2}\left(1-\frac{1}{(p-1)^2}\right)
> \prod_{\substack{p\mid N\\ p>2}}\frac{p-1}{p-2},
> ```
>
> for every allowed choice of the auxiliary tests, outside at most `O(XL^{-H})` even targets, and
> simultaneously for every `h\ge1` and `0<\kappa\le1`,
>
> ```latex
> |T^\times(N)|\ll NL^{-H},
> \qquad
> \mathcal R_{N,h}(\kappa)
> =
> \kappa^{1/h}\frac{\mathfrak S(N)}{2}\,N
> +O\bigl(NL^{2-A}\bigr).
> ```
>
> Constants and the starting point depend only on `\eta,s,C,A,H`; take
> `X\ge\max\{\exp(10^{40}),X_0(\eta,s,C,A,H)\}`. The threshold is ineffective because of the
> Siegel–Walfisz input. The exceptional set may depend on the lists.

Consequently every procedure whose final comparison guarantees

```latex
\bigl|\mathcal L_h(1+\kappa v)\bigr|^{1/h}\le B_{N,h}
\qquad\text{for every }v\in\mathcal V_{N,h}
```

has `B_{N,h}\ge\mathcal R_{N,h}(\kappa)`, and for fixed `\kappa>0` the infimum over `h` leaves at least
`\mathfrak S(N)N/2-O(NL^{2-A})\gg_\kappa N`, which is not `o(N)`. The first-round verdict table records:
construction **refuted**, conditional reduction **refuted**, no-go **delivered**, all within this class.

**What this does not cover.**

* A comparison that uses the exact values of the multiplier `1+\kappa v` at individual labels, rather
  than only the constraints (1) and (3), is outside the class.
* A different notion of uniformity is outside the class.
* The exceptional targets are not controlled. The estimate for `T^\times(N)` is an almost-all
  statement, and a uniform estimate needs the exceptional set as well.
* At `h=1` the admissible tests satisfy

  ```latex
  \mathcal L_1(v)
  =
  \sum_{k\in B}v(k)\,\mathbf 1_{\mathbb P}(k)\log k\,G(k)
  +O\bigl(NL^{2-A}\bigr),
  ```

  so a one-copy refinement must control this prime-pair term or avoid the uniformity requirement. For
  example, requiring `v(k)=0` at prime `k` removes this source of variation while leaving the original
  sum to be estimated.
* The unrestricted bridge, a conditional reduction outside this class, and a general no-go remain open.

**A consequence for unweighted tests.** Let `P_0` be any linear combination of the moment functions of
(1) with `0\le b\le C-1` on the prime support, extended arbitrarily to reflected proper powers. Let
`H_0` be `P_0` plus any finite sum

```latex
\sum_{\substack{d\le D\\ d\mid k}}\ \sum_\nu
a_{d,\nu}\,\psi_{d,\nu}(N-k)\,e\bigl(P_{d,\nu}(k/d)\bigr),
\qquad
\sum_\nu|a_{d,\nu}|\le L^K\tau(d)^C ,
```

with listed functions, real polynomials `P_{d,\nu}` of degree `<s`, a fixed `K>2`, and
`e(x)=e^{2\pi i x}`. Then, outside `O(XL^{-H})` targets, for any fixed `R>0`,

```latex
\inf_{H_0}\sum_{k\in B}G(k)\,\bigl|F(k)-H_0(k)\bigr|
=
Q_N+O_{R,K}\bigl(NL^{-R}\bigr),
\qquad
Q_N=\sum_{k\in B}\mathbf 1_{\mathbb P}(k)\log k\,G(k).
```

The first-round argument was audited line by line; the audit found no error. One line in the
singular-series tail is replaced by the Euler-product bound
`|\mathfrak S(N)-\mathfrak S_P(N)|\ll 1/(P\log P)`, which is stronger. The result is paper-level, not
Lean-verified.

### 4.6 The almost-all estimate obtained in the first round

The first-round theorem also proves, outside at most `O(XL^{-H})` even targets in `(X,2X]`,

```latex
|T^\times(N)|\ll NL^{-H}.
```

The proof combines a quantitative Gowers-uniformity estimate for `\mu` and the Liouville function
(Matthiesen–Teräväinen–Wang, arXiv:2405.12190, Proposition 4.1 and Remark 4.2) with the classical
circle method and Siegel–Walfisz for the prime-pair term. The bound for `R_N` in §1 transfers it to
`T(N)`.

This is a genuine positive statement, but it is almost-all: it does not give the uniform estimate of
§6.1, and controlling the exceptional targets is part of what remains open. It is paper-level, its
constants are ineffective, and its threshold is `X\ge\exp(10^{40})`; at accessible `N` it is not
visible numerically.

### 4.7 The divisor-index threshold (second round)

The second round refuted a second subclass of the admissible inputs of §6.2(6). Its comparison is
defined as follows; the notation of §4.5 is retained.

Fix `0<\eta<1`, integers `s\ge2`, `C\ge1`, and `A>2`, `H>0`, and use `M=\lceil L^C\rceil`,
`D=\lfloor X\exp(-L^\eta)\rfloor`, `Y_d=\lfloor X/d\rfloor` and the lists of §4.5, fixed before `N` for
all `d\le D`. For a set `\mathcal D\subseteq[1,D]` of divisor indices, retain the moment conditions (1)
and the box conditions (2)–(3) of §4.5, with the sum in (3) taken over `\mathcal D^J` only. Thus, for
every nonempty `J\subseteq[h]`, with the other coordinates fixed and `z_i=d_it_i` on `J`,

```latex
\sum_{\mathbf d\in\mathcal D^J}
|\mathcal B_{\mathbf d}|
\prod_{i\in J}\tau(d_i)^C
\max_{\psi_i\ \mathrm{on\ the\ list}\ d_i}
\|f_{\mathbf d,\psi}\|_{s,\mathcal B_{\mathbf d}}
\;\le\;
\bigl(NL^{-A}\bigr)^{|J|}.
\tag{3'}
```

The final bound on the all-ones input must be valid for every `u=1+\kappa v`, `0<\kappa\le1`, where `v`
is real, `|v|\le1`, satisfies those constraints, and vanishes outside `(\mathcal S_N\setminus E)^h`.
Here `E` is a set of additional labels whose values the comparison may read exactly, and, with
`Z=X^{1/5}`,

```latex
P_-=(0.7Z,0.8Z],\qquad P_+=(1.3Z,1.6Z],\qquad P=P_-\cup P_+,
```

```latex
Q=(X^{0.19},X^{0.21}]\setminus P,\qquad
\mathcal B_0=\{n:\exists\,p\in P,\ q\in Q,\ pq\mid n\},
```

```latex
\mathcal S_N=\{k\in B:N-k\ \text{prime},\ k\in\mathcal B_0\}.
```

Every word with a coordinate outside `\mathcal S_N\setminus E` has multiplier exactly one. Neither a
prime power `k` nor a reflected proper prime power lies in `\mathcal S_N`.

Fix `0<\omega<1/100` and write `\log_X d=(\log d)/L`. The comparison is granted, for free, the index
set

```latex
\mathcal D_0=\{1\le d\le D:\ d\notin\mathcal B_0,\ 
|\log_X d-3/5|>\omega,\ |\log_X d-4/5|>\omega\}.
```

> **Theorem (second round, T-nogo).** Fix `0<\delta<2/5`. There is an integer `K=K(s,C,A)` such that,
> outside `O(XL^{-H})` even targets in `(X,2X]`, the following holds simultaneously for all `h\ge1`,
> `0<\kappa\le1`, all `E` with `|E|\le XL^{-K}`, and all `\mathcal D\subseteq[1,D]` with
> `|\mathcal D\setminus\mathcal D_0|\le X^{2/5-\delta}`:
>
> ```latex
> \sup_{v}\bigl|\mathcal L_h(1+\kappa v)\bigr|^{1/h}
> \ \ge\ c_{\delta,\omega}\,\kappa^{1/h}N .
> \tag{4}
> ```
>
> The supremum is over the comparison defined above. There is in fact one admissible one-copy `v_1`
> for each `N,E,\mathcal D` with `|\mathcal L_1(v_1)|\ge c_{\delta,\omega}N`, and the two signs of
> `v_1^{\otimes h}` suffice. Also `|\mathcal S_N|\ll X/L^2` for every target. The constants and the
> ineffective starting point are uniform over the allowed lists, with
> `X\ge\max(\exp(10^{40}),X_0(\eta,s,C,A,H,\omega,\delta))`; the exceptional set may depend on the
> lists.

**What the comparison may and may not use.** Arbitrary computation and side information independent of
the auxiliary multiplier are allowed, as are target-dependent choices of the additional indices and
labels. The comparison knows the upper budget in (3'). Reading the actual value of the left side of
(3') is outside the interface. No blocking and no additional price is used.

**Why this differs from §4.5.** With all divisor indices the one-copy identity of §4.5 already rules
out an order-`N` perturbation vanishing on the primes. Here almost all labels can be fixed and almost
all indices retained by count, and control is lost only when the wrong indices are omitted. Indeed
`\sum_{p\in P}1/p\ll 1/L` and `\sum_{q\in Q}1/q\ll1`, so `|\mathcal B_0\cap[1,y]|\ll y/L`, and the two
windows omitted from `\mathcal D_0` contain `O(X^{4/5+\omega})` integers in total and lie above `U^2`.
Also `U^2\le D` eventually for every fixed `\eta<1`.

**Corollary for comparisons.** Fix `\kappa>0` in the stated range. A certificate required to dominate
all tested values consistent with its information on the all-ones input must return at least
`c_{\delta,\omega}\kappa N`, even after optimizing over `h`. This applies to arbitrary deterministic
choices made after inspecting the fixed array. For adaptive exact readings, follow the path on which
every answer is one and collect its labels into `E`; the witness agrees on every such reading, including
every word containing a read label, and for a point query at a whole word it suffices to put the first
coordinate in `E`. The budget therefore also allows `\lfloor XL^{-K}\rfloor` adaptive word queries,
regardless of `h`. A conditional argument whose auxiliary premises are true for the target and shared
across the admitted multipliers meets the same lower bound.

### 4.8 Sharpness at exponent `2/5`, and what the second round does not cover

**Sharpness for variation.** On every sufficiently large target, if `[1,U^2]\subseteq\mathcal D`, every
admissible `v` satisfies

```latex
\bigl|\mathcal L_h(v)\bigr|^{1/h}\ll_s NL^{2-A}.
\tag{5}
```

The upper bound uses only the vanishing of `v` when a coordinate is a prime power and (3') for `J=[h]`
with twist `1`. With the free information `\mathcal D_0`, adding the missing indices through `U^2`
costs `O(X^{2/5}/L)`; even with no free indices, `U^2` suffice. The exponent `2/5` is therefore sharp
with or without `\mathcal D_0`. The constants in (4) need not stay positive as `\delta` decreases to
zero.

**Corollary for the full cutoff.** When all indices through `U^2` are included, the supremum in (4)
lies between `|T^\times(N)|` and `|T^\times(N)|+O_s(NL^{2-A})`, by `v=0`, (5) and the triangle
inequality, uniformly in `h`. On the almost-all set of §4.6 this supremum is `o(N)`, while the
restricted comparison of §4.7 still fails on the intersection of the two good sets. The upper bound for
variation alone says nothing small about the central value.

**The mechanism.** The witness is built from the two cutoffs in the truncated convolution. With
`\rho=\min(\delta,\omega)/5`,

```latex
Q_-=(X^{1/5-2\rho},X^{1/5-\rho}],\qquad
Q_+=(X^{1/5+\rho},X^{1/5+2\rho}],\qquad Q_*=Q_-\cup Q_+\subseteq Q,
```

the weights `\alpha_p` are `1` on `P_-` and a constant negative value on `P_+` with
`\sum_{p\in P}\alpha_p/(p-1)=0`; the weights `\beta_q` are defined in the same way on `Q_*,Q_-,Q_+`;
and

```latex
A_1(n)=\sum_{p\in P,\ p\mid n}\alpha_p,\qquad
A_2(n)=\sum_{q\in Q_*,\ q\mid n}\beta_q,\qquad
W(n)=A_1(n)A_2(n).
```

On a slice `k=dt` the difference `R_d(t)=W(dt)-W(d)` is Gowers-uniform for every regular `d`, so the
slice sum is controlled by `W(d)`. The divisors with `W(d)\ne0` are exactly those containing a selected
pair `p\in P`, `q\in Q_*`, and those are among the indices omitted from `\mathcal D_0`. With
`G_*(k)=\mathbf 1_{1\le k<N/2}\mathbf 1_{N-k\ \mathrm{prime}}\log(N-k)`, the main term is

```latex
\sum_k W(k)F(k)G_*(k)
=
-\left(\frac52\log(8/7)\,\rho+o(1)\right)N,
\qquad
\mathcal L_1(v_1)
=
-\left(\frac{5\log(8/7)}{512}\rho+o(1)\right)N ,
```

so one may take `c_{\delta,\omega}=5\rho\log(8/7)/1024`.

**What this does not cover.**

* The uniform estimate for `T^\times(N)`, including the exceptional targets of §4.6, and hence the
  estimate for `T(N)` via §1.
* An unrestricted bridge, or a conditional reduction meeting N1–N5. A proof may exploit the specific
  all-ones multiplier, or information that distinguishes it from the two witnesses; §6.4 excludes
  information that is the estimate in disguise.
* A no-go covering the unrestricted inputs of §6.2. The results do not restrict the use of arithmetic
  data outside the comparison requirement of §4.7. Even within the tested interface, the optimal
  logarithmic cost at the exponent `2/5` is undetermined.

**Audit status and inputs.** The second-round argument was audited by hand; no fatal error was found.
Two points are recorded. First, in the proof of (5) the cyclic group is taken of size between `4Y_d`
and `8Y_d`, while identifying the group cube sum with the integer box norm needs a size above
`(s+1)Y_d`; for `s\ge3` the size should be at least `(s+2)Y_d`, which does not change the Fourier
`\ell^1` bound. Second, the Gowers-uniformity step for `R_d` is the crux and its descent is sketched.
The cited tools were checked against their sources and have the form used: the inverse theorem of
Leng, Sah and Sawhney (arXiv:2402.17994, Theorem 1.2); Lemma 3.10, Definition 4.1, Proposition 4.3 and
the end of the proof of Proposition 7.1 of Teräväinen (arXiv:2610.03707v2); and Bombieri–Vinogradov in
the form quoted from Strömbergsson's notes. The result is paper-level, not Lean-verified, and it is not
yet recorded as a milestone in `ATG.md`.

### 4.9 The polynomial-extraction obstruction (third round)

The third round refuted a third subclass of the admissible inputs of §6.2(6), and the first one that
applies to the actual all-ones input rather than to a class of multipliers. The paper attaches a formal
variable `z_p` to each prime `p<N`, splits them into `x=(z_p)_{p\le N/2}` and `y=(z_p)_{N/2<p<N}`,
puts `\Lambda_z(p^i)=z_p\log p`, and writes

```latex
\mathcal P_N(x,y)=\sum_{k\in B}\Lambda_z(N-k)
  \sum_{\substack{mn=k\\ m,n>U}}a_m\Lambda_z(n).
```

Thus `\mathcal P_N(\mathbf 1,\mathbf 1)^h` is the sector sum at `h\,e_B` divided by `\varphi(N)^h`.
Repeated occurrences of a prime use the same variable, also across copies. The variables record formal
identities in a proof; no price or pressure is evaluated at other variable values, and no independence
of prime logarithms is assumed.

For `\mathcal C\subseteq B` with `N-k` prime on `\mathcal C`, and a set `E` of labels, let `\Pi` keep
the component of bidegree `(h,h)` in `(x,y)` after setting `y_r=0` unless
`N-r\in\mathcal C\setminus E`. In particular `\Pi` kills every word having a label outside
`\mathcal C\setminus E`.

**The certificate.** An identity over `\mathbb C`

```latex
\mathcal P_N^h=H+A+\sum_{j=1}^{g}f_jB_j+J,
\qquad \Pi H=0,\quad \operatorname{rank}(\Pi A)\le R.
\tag{2}
```

Rank means matrix rank in the ordinary monomials `x^\alpha,y^\beta`, so that `R` counts separated
products after collection. Each `f_j` is homogeneous of positive degree in `x` alone or in `y` alone;
the cofactors `B_j` are arbitrary polynomials in both sets of variables; and `g,R` may depend on the
entire input and on `h`. The proof may use arbitrary signed estimates for the entire extracted part
`H+A+\sum f_jB_j`, including cross-cancellation. It must pay separately for `J`, with cost at least

```latex
\Gamma(J)=\inf_{J=\sum_i u_i(x)v_i(y)}
 \sup_{|x_p|\le1}\Big(\sum_i|u_i(x)|^2\Big)^{1/2}
 \sup_{|y_r|\le1}\Big(\sum_i|v_i(y)|^2\Big)^{1/2},
\tag{3}
```

the infimum running over finite polynomial factorizations. Cauchy–Schwarz gives
`|J(\mathbf 1,\mathbf 1)|\le\Gamma(J)`. The returned bound is required only to be at least
`\Gamma(J)^{1/h}`; the case `J=0` requires no norm estimate.

Put `b_h(t)=\binom{t+h-1}{h}` for `t\ge1`, `b_h(0)=0`, and
`s_h(R)=\min\{t\in\mathbb Z_{\ge0}:b_h(t)\ge R\}`.

> **Theorem (third round, T-nogo).** Fix `0<\delta<1/2` and put `L=\log X`. For
> `X\ge\max\{\exp(10^{40}),X_0(\delta)\}`, outside `O_\delta(X^{4/5}L^4)` even `N\in(X,2X]`, there
> exists `\mathcal C\subseteq B\setminus\mathcal S_N` of size `\asymp_\delta X/L^2` consisting of
> composite labels with prime reflections. For some `c_\delta>0`, simultaneously for every
> `|E|\le c_\delta X/L^2`, every integer `h\ge1` and every identity (2),
>
> ```latex
> g+s_h(R)\le(1-\delta)D_N
> \quad\Longrightarrow\quad
> \Gamma(J)^{1/h}\ge c_\delta N .
> \tag{4}
> ```
>
> Here `D_N=\pi(N/(2U))\sim\frac58 N^{4/5}/\log N`. For every sufficiently large target and every
> `0\le g\le D_N`, an exact identity with `J=0` exists with `R\le b_h(D_N-g)`. Sharpness concerns
> algebraic extraction only.

**Why this differs from §4.5 and §4.7.** The obstruction concerns identities for the actual all-ones
input. A proof can see all of `N,F,G`, every sign, every logarithm and the complete array, and it may
treat every word touched by the perturbations of §4.7 separately: all words with a coordinate in
`\mathcal S_N` can go into `H`, with their true values available, so a procedure can inspect every
multiplier there and reject both witnesses of §4.7. The rank argument uses no estimate for a perturbed
sector, and it applies even to the exact identity problem `J=0`. The counting step of §2.5 never
enters, since all arguments are at fixed `h` and no transform is blocked.

**The mechanism.** `\mathcal C` is built from labels `k=qm` with `q\asymp_\delta X^{4/5}` prime, `m`
squarefree just above `U`, and `N-qm` prime. A mean-square estimate for the exponential sums of the
squarefree indicator on a slice, together with a sieve lower bound for the comparison sum, gives,
outside `O_\delta(X^{4/5}L^4)` targets, at least `(1-\delta/4)D_N` such primes `q` with
`\gg_\delta Z/L` usable `m`, where `Z=X^{1/5}`. After the substitutions `x_{q_i}=u_i`,
`y_r=\operatorname{sgn}(c_{ir})\,(w/w_i)\,v_i` and bidegree selection, the left side of (2) becomes
`w^h(\sum_i u_iv_i)^h`; a quotient-dimension and trace-norm argument then gives
`\Gamma(J)\ge(c_\delta N)^h`.

**Verdicts recorded by the paper.** For certificates (2)–(3) with `g+s_h(R)\le(1-\delta)D_N` and any
fixed `0<\delta<1/2`: construction refuted, conditional reduction refuted — any auxiliary premise true
on all sufficiently large targets still leaves (4) in force, including premises specific to the all-ones
input — and no-go delivered. The paper states that this is a subclass of §6.2(6) and covers uses of
§6.2(1), (2) and (5) that end in an identity of the stated type.

**What this does not cover.**

* **Unrestricted construction.** The task is still to control the signed value uniformly, including
  exceptional targets. With `H=0` and a separate charge as in (3), (4) forces
  `g+s_h(R)\ge(1-o(1))D_N` on a density-one set for any uniform `o(N)` certificate; the matching
  identity supplies no such signed estimate.
* **Conditional reduction.** A premise meeting N1–N5 outside this class is still required. The
  threshold alone gives no bound on the extracted part.
* **Unrestricted no-go.** Identities with more factors, cancellation between `J` and the extracted
  part, and methods that operate directly on the numerical values without a formal identity are open.
  The allowed data determine the scalar to arbitrary precision, so a lower bound for all sound
  numerical upper bounds would have to address the actual size of that scalar.

**Audit status and inputs.** The third-round argument was audited by hand; no error was found. Two
notational points are recorded. First, in the mean-square estimate the set `qI` must be read as the
interval `(qaZ,qbZ]`; with the set-of-multiples reading one has `f_q=q\,l_q`, so the estimate is false
at `\alpha=0`. Second, the local density in the sieve lower bound is written
`\prod_{p\le W,\ p\nmid N}(1-1/(p(p-1)))`, a valid lower bound, whereas the exact density for
`p\nmid N` is `\prod(1-1/(p^2-1))`. The two references are lecture notes (Sutherland for the PNT in
fixed progressions, Ramaré for the Montgomery–Vaughan Brun–Titchmarsh bound). The result is
paper-level, not Lean-verified.

### 4.10 The adaptive-approximation obstruction (fourth round)

The fourth round refuted a fourth subclass of the admissible inputs of §6.2(6), and the second one that
applies to the actual all-ones input. It concerns a proof that estimates the numerical error of a
separated approximation of the sector's bilinear form.

**The table.** With `S=T^\times(N)`, `U=\lfloor N^{1/5}\rfloor` and `D_N=\pi(N/(2U))`, the one-copy
sector value expands into the real table

```latex
M_{qr}=(\log q)(\log r)
\sum_{\substack{i,l\ge1,\ m>U,\ q^i>U\\ k=mq^i\in\Omega,\ N-k=r^l}}a_m,
\qquad \sum_{q,r}M_{qr}=S ,
\tag{5}
```

indexed by primes `q\le N/(2U)` and `r<N`, where `\Omega=\{1\le k<N/2:(k,N)=1\}`. All logarithms have
their actual values. For `t\ge1` let `M^{[t]}` be `M^{\otimes t}` collected by the multisets of row and
column primes, with no factorial divided out: the entry `M^{[t]}_{\alpha\beta}` is the sum over all
ordered tuples with these two multiplicity vectors. For `0<\delta<1/2` put
`d=\lfloor(1-\delta)D_N\rfloor` and `m=b_t(d)=\binom{d+t-1}{t}`.

**The certificate.** Choose any factorization `h=tj` into positive integers. Let `C` be a rectangular
submatrix of `M^{[t]}` on all multisets of size `t` from `d` chosen rows and all multisets of size `t`
from chosen columns, so that `C` has `m` rows. Introduce real test weights `x,y` on the rows and columns
of `C`, each coordinate in `[1-\rho,1]` with `0<\rho\le1`, a real matrix `K` of rank at most `R`, a
scalar `c` and vectors `u,v`, and put

```latex
P(x,y)=c+u^Tx+v^Ty+x^T(C+K)y,
\qquad \Phi(x,y)=P(x,y)^j .
\tag{6}
```

With `P_*=P(\mathbf1,\mathbf1)` and `A` the sum of the entries of `M^{[t]}` outside `C`, minus
`c+u^T\mathbf1+v^T\mathbf1+\mathbf1^TK\mathbf1`, the identity used at the actual input is

```latex
S^h=\sum_{i=1}^{j}\binom ji A^iP_*^{\,j-i}+\Phi(\mathbf1,\mathbf1).
\tag{7}
```

All choices may depend on `N,F,G`, the entire normalized array, the signs, all logarithms, the pressure,
the exact all-ones multiplier and arbitrary further arithmetic information, including the exact treatment
of all words touched by §4.7. Data depending on `x,y` during approximation must pass through the
following interface.

**Adaptive interaction.** One party sees `x`, the other `y`. The public data and the previous messages
fix the speaker, the message type and the stopping rule; a message then depends only on the speaker's
input; the transcript `\tau` is the list of messages. Use either of these deterministic rules.

* **Continuous.** The entire transcript is a continuous map to `\mathbb R^g` with a fixed number of
  slots. The messages may be nonlinear.
* **Affine and binary.** Each path uses at most `g` exact real messages and `b` bits. For fixed previous
  messages an exact message is affine in the speaker's input. A bit can be any Borel yes-or-no test of
  that input. Choices of coefficients, tests and stopping can be adaptive, and no regularity across
  histories is required.

At the end the approximation may be `L_\tau(x)+H_\tau(y)` for completely arbitrary functions, and the
certificate may use arbitrary signed cancellation between this approximation at the actual input and the
sum over `i` in (7). The error charge is

```latex
\mathcal E=\tfrac14\sup\bigl\{|\Delta\Phi|:\ \text{all four corners have the same transcript}\bigr\},
\tag{8}
```

where `\Delta\Phi=\Phi(x,y)-\Phi(x',y)-\Phi(x,y')+\Phi(x',y')` for a rectangle with corners
`(x,y),(x',y),(x,y'),(x',y')`. Both terminal functions disappear in this difference, so any uniform
absolute approximation error is at least `\mathcal E`. The returned bound is required only to satisfy
`B_N\ge\mathcal E^{1/h}`; the values of `|\Phi|` at other inputs may be arbitrarily large.

> **Theorem (fourth round, T-nogo).** Fix `0<\delta<1/2`, put `L=\log X`, and take
> `X\ge\max\{\exp(10^{40}),X_0(\delta)\}`. Outside `O_\delta(X^{4/5}L^4)` even `N\in(X,2X]`, for every
> set `E` of at most `c_\delta X/L^2` additional labels, there are `d` primes `q>\sqrt N` and disjoint
> sets of primes `R_q\subset(N/2,N)`, with `N-r\notin\mathcal S_N\cup E` for `r\in R_q`, such that the
> following holds simultaneously for every `t,j,\rho`, for all choices in (6), and for every protocol
> under either rule. Write `k=m-R-g` and assume `k\ge\delta m`. Then
>
> ```latex
> B_N\ \ge\ \mathcal E^{1/h}\ \ge\
> c_\delta N\rho^{2/t}\,2^{-b/[h(k-\mathbf1_{j>1})]} ,
> \tag{9}
> ```
>
> with `b=0` under the continuous rule. On the selected submatrix there are choices with uniform
> approximation error `E_0` on the original box satisfying
> `E_0^{1/h}\le C_\delta N\rho^{2/t}2^{-b/(hk)}` for `k>0`, and with `R+g\ge m` zero error is possible
> under either rule.

**Restriction to the actual path.** For affine messages alone there is a local version. Use the
two-sided box `[1-\rho,1+\rho]` and take the supremum in (8) only over rectangles having
`(\mathbf1,\mathbf1)` as one corner, all four corners giving its transcript; denote this charge by
`\mathcal E_*`. Then (9) holds with `\mathcal E_*` in place of `\mathcal E` and `b=0`, for certificates
paying only this charge.

**Corollary for the full table.** Suppose (6) uses all of `M^{[t]}`. Fix `0<\eta<1/2`, put
`n_0=b_t(\lfloor(1-\eta)D_N\rfloor)`, and suppose `R+g\le n_0`, `b\le C_1hn_0` and
`\rho\ge e^{-C_0t}`. Then the error charge still costs `\gg_{\eta,C_0,C_1}N` on the stated density-one
set. Conversely the whole table has at most `b_t(D_N)` rows, so rank corrections and exact transmissions
totaling `b_t(D_N)` suffice for zero error.

**Why this differs from §4.5, §4.7 and §4.9.** The obstruction concerns a numerical error estimate on the
actual all-ones input, and it needs neither a comparison valid throughout a class of multipliers, nor an
identity in the prime-logarithm variables, nor a projective norm bound on a residual. The prime variables
of §4.9 are used only to import a fact about the actual one-copy table: the theorem of §4.9 at `h=1` with
gap `\delta/2` supplies `d` rows of weight at least `aN/(2D_N)`, and the chosen columns are private to
their rows. The weights in (6) are real arguments of a numerical approximation on a small box, and the
quantity tested is a four-corner difference after arbitrary signed corrections on each side, which may
depend on the transcript. A large error can be forced even when the procedure identifies the all-ones
multiplier exactly and accepts no other multiplier.

**The mechanism.** Every surviving column has at most one nonzero entry among the chosen rows, so each
column of `C` belongs to a unique row and the row masses are
`\lambda_\alpha=(t!/\prod_i\alpha_i!)\prod_i(w'_i)^{\alpha_i}` with `w\le w'_i\le2w` and
`dw\asymp_\delta N`. A generating-function estimate gives
`\sum_\alpha\log^+\bigl(N^t/(m\lambda_\alpha)\bigr)\le C_\delta tm`, and Cauchy–Binet then gives
`\det(D_*|_V)^{1/s}\ge(c_\delta N)^t/m` for every subspace `V` of dimension `s\ge\delta m/2`, where
`D_*=\operatorname{diag}(\lambda_\alpha)`. After the substitution
`x_\alpha=a_0+a_1p_\alpha`, `y_\beta=a_0+a_1\operatorname{sgn}(C_{\alpha(\beta),\beta})z_{\alpha(\beta)}`
with `a_0=1-\rho/2` and `a_1=\rho/2`, the cross term becomes `a_1^2p^T(D_*+J)z` with
`\operatorname{rank}J\le R`, and a vertex of the cube intersected with `\ker J` gives
`M_0=\max|P_0|\ge a_1^2(c_\delta N)^t`. Shrinking to cubes of relative size `\theta=1/16` around a
maximizer produces a region of constant sign, on which
`|s_1^j-s_2^j|\ge j(M_0/2)^{j-1}|s_1-s_2|`. Under the continuous rule, an odd map
`v:S^n\to[-1,1]^m` with `m-n` saturated coordinates, `n=g+R+2`, and Borsuk–Ulam applied to
`\bigl(\tau(v,v),J_2v,\ell_1(v),\ell_2(v)\bigr)` give four corners `(\pm w_1,\pm w_1)` in a single
transcript. Under the affine-and-binary rule, Gaussian disintegration fixes each real message at a level
that does not decrease the measure, each bit is fixed at its more probable value, and the symmetric
volume product bound `|H|\,|H^\circ|\le|B_2^s|^2` converts the retained volume into the error charge.
The upper bound transmits `g` coordinates exactly and `k` coordinates in a uniform subdivision into
`2^{\lfloor b/k\rfloor}` parts.

**Verdicts recorded by the paper.** For certificates (6)–(8) with `k\ge\delta m` and any fixed
`0<\delta<1/2`: construction refuted, conditional reduction refuted — any auxiliary premise true on all
sufficiently large targets still leaves (9) in force, including premises specific to the all-ones input —
and no-go delivered. The paper states that this is a subclass of §6.2(6) and that it covers proofs which
estimate the numerical error of a separated approximation.

**What this does not cover.**

* **The signed part.** The signed part of (7) still needs a uniform estimate even at zero approximation
  error, and the matching upper bound says nothing small about it.
* **Other payment rules.** A proof may charge only a central error, cancel the error against the signed
  part, use other information rules, or avoid these approximations entirely.
* **Bits on the actual path.** The local version excludes bits: a bit may test whether the first input is
  exactly `\mathbf1`, and a second bit may do the same on the other side, isolating the central input in
  a singleton leaf. The uniform charge (8) still covers such a protocol, because a separately certified
  uniform error must control other leaves; the local charge `\mathcal E_*` gives no bound on the
  singleton alone.
* **Unrestricted construction and no-go.** The uniform estimate for `T^\times(N)` including the
  exceptional targets, an unrestricted bridge, a conditional reduction meeting N1–N5 outside the four
  closed classes, and a no-go covering the unrestricted inputs of §6.2 remain open. The allowed data
  determine the scalar to arbitrary precision, so a lower bound for all sound numerical upper bounds
  would have to address the actual size of that scalar.

**Audit status and inputs.** The fourth-round argument was audited by hand, with independent numerical
checks on small instances; no error was found. Five points are recorded. The row-mass identity is stated
with the per-column multiplicity `t!/\prod_r\beta_r!` rather than `t!/\prod_i\alpha_i!`, and the
printed formula is recovered by the multinomial theorem. The constant in the passage from the
geometric-mean bound to the determinant bound is `c_\delta=e^{-2C_\delta/\delta}`. The upper-bound
difference estimate uses `\max_\alpha|\widehat x_\alpha-x_\alpha|` rather than a sum over rows.
Borsuk–Ulam, Brunn–Minkowski and the existence of the minimizer in the volume-product argument are given
as sketches of standard results. The only arithmetic input beyond §3.3 is §4.9 at one copy with gap
`\delta/2`. The result is paper-level, not Lean-verified.

---

## 5. The general obstructions — do not re-derive

**O1 — no bridge on a scale-closed class under the trivial valuation.** Under the trivial valuation,
for every `c\ne0`,

```latex
P(\mathrm{scale}_c a)=P(a),
\qquad
S_{\mathrm{scale}_c a,n,d}=c^n\,S_{a,n,d},
```

so on a class closed under nonzero scaling no statement
"`P(a)\le-\delta\Rightarrow|S_{a,n,d}(z)|\le B`" can hold. The escape is a **normalization**; the
encoding of §3 is normalized, so O1 does not apply to it.

**O2 — a magnitude-sensitive valuation alone does not supply the bridge.** For **every** `v` and every
price `p` over `v`,

```latex
\mathrm{cost}(\mathrm{scale}_c a)=\log v(c^n)+\mathrm{cost}(a),\quad
\mathrm{rate}(\mathrm{scale}_c a)=\mathrm{rate}(a)+\log v(c),\quad
P(\mathrm{scale}_c a)=P(a)+\log v(c).
```

A price is scale-blind **exactly** when `v` is the trivial absolute value. If some `c_0` has
`v(c_0)<1` and `|c_0|>1` — automatic for every `v` nontrivial on `\mathbb{Q}` — scaling by `c_0^k`
drives the pressure to `-\infty` while the encoded magnitude grows like `|c_0|^{kn}`.

**O3 — no transport-invariant bridge.** A Galois-invariant predicate on the weight class is
obstructed, conditional on algebraic independence of the logarithms of the primes.

**O4 — no bridge stable under sparse rational weight changes.** Unconditional.

**O5 — prices are sign-blind.** Prices are subadditive and monotone, and there is no integrality,
house or algebraicity hypothesis anywhere.

**O6 — two budgets on two different objects.** Any divisibility-plus-size argument must keep the
`p`-adic and the Archimedean budget on two different objects; a single nonzero integer cannot carry
both.

**O7 — algebraicity is at Schanuel level.** Any requirement that `T^\times(N)` be algebraic is at
Schanuel level. The standard repair keeps the logarithmic weights outside the coordinates: replace
`D_\chi,P_\chi` by algebraic-integer sums `A_\chi(r),B_\chi(s)` and reinsert the weights by a
compatible polarization.

**O8 — the Archimedean candidate is not a candidate.** No price exists over the complex modulus.

**O9 — the obvious encodings cannot contract for valuation reasons.** For an array with trivial label
view, origin placements and zero score, every nonzero sector has cost `0` under the trivial absolute
value, so its pressure is exactly `0`; and for every `v` and every price,
`\log v(a(l,d))+\sigma(d)\le P_p(a)`.

**O10 — the surviving norm and the sparse local signed majorization are refuted.** This is §4.1–§4.2.

**O11 — a bridge valid throughout a uniform test class is refuted.** For the class `\mathcal V_{N,h}`
of §4.5, `\mathcal R_{N,h}(\kappa)=\kappa^{1/h}\mathfrak S(N)N/2+O(NL^{2-A})` outside `O(XL^{-H})`
targets, so every bound that must hold for every `v\in\mathcal V_{N,h}` is at least a constant times
`N`. A bridge that reads the multiplier at individual labels, or uses a different notion of
uniformity, is outside this obstruction. This is §4.5.

**O12 — the divisor-index threshold.** For the comparison of §4.7, with the free index set
`\mathcal D_0`, at most `X^{2/5-\delta}` additional indices and at most `XL^{-K}` exactly read labels,
`\sup_v|\mathcal L_h(1+\kappa v)|^{1/h}\ge c_{\delta,\omega}\kappa^{1/h}N` outside `O(XL^{-H})`
targets, while with all indices through `U^2` the same supremum lies within `O(NL^{2-A})` of
`|T^\times(N)|`. The exponent `2/5` is the threshold for the number of divisor indices. This is
§4.7–§4.8.

**O13 — the polynomial-extraction threshold.** For certificates of the form (2)–(3) of §4.9 on the
actual all-ones input, with `g+s_h(R)\le(1-\delta)D_N`, the remainder charge satisfies
`\Gamma(J)^{1/h}\ge c_\delta N` outside `O_\delta(X^{4/5}L^4)` targets, and at the threshold an exact
identity with `J=0` exists. The threshold `D_N=\pi(N/(2U))\sim\frac58 N^{4/5}/\log N` is sharp for
algebraic extraction, so a certificate of this form must extract almost all of the `D_N` available
first primes. This is §4.9.

**O14 — the adaptive-approximation threshold.** For certificates that write the sector as `S^t=P_*+A`
with a rank-`R` correction and pay separately for the numerical error of `\Phi(\mathbf1,\mathbf1)`
obtained through a two-party protocol with `g` real messages and `b` bits, the error charge satisfies
`B_N\ge\mathcal E^{1/h}\ge c_\delta N\rho^{2/t}2^{-b/[h(k-\mathbf1_{j>1})]}` whenever
`k=m-R-g\ge\delta m`, outside `O_\delta(X^{4/5}L^4)` targets, and `D_N` exact transmissions give zero
error, so at one copy the threshold `(1-o(1))D_N` is asymptotically sharp for the approximation. With
`\rho\ge e^{-C_0t}` and `b\le C_1hm` the charge stays `\gg_{\delta,C_0,C_1}N`. A proof that charges only
a central error, cancels the error against the signed part, uses other information rules, or avoids the
approximation entirely is outside this obstruction. This is §4.10.

---

## 6. The problem

### 6.1 Positive resolution: what a bridge must do

Produce a theorem that turns the pressure statement of §3.3 into

```latex
|T^\times(N)|\le\varepsilon N
\qquad\text{for every }\varepsilon>0\text{ and all sufficiently large even }N,
```

or directly into `|T(N)|\le\varepsilon N`. It must be uniform in `N`; it must be tied to the
**normalized** encoding of §3; and it must carry content beyond the pressure inequality.

### 6.2 Admissible inputs

The following families are admissible, each only after its precise interface and its non-vacuity
conditions are stated:

1. **A second Archimedean size input combined with divisibility/valuation information**, with the two
   budgets on **two different objects** (O6), and with the algebraicity issue handled as in O7.
2. **A product-formula argument** tying a `p`-adic smallness statement to an Archimedean size
   statement, again on two different objects.
3. **An exact evaluation** through the wire law, in an encoding whose pressure is computable — noting
   that the wire value is nonnegative.
4. **An embedding-tied price.**
5. **Rational approximations to logarithms**, or arguments using `e^{\ell_p}=p`.
6. **Real-summand score bounds**, or other genuinely arithmetic input. Four subclasses of this family
   are now closed: a procedure whose final comparison must hold for every test in the class
   `\mathcal V_{N,h}` of §4.5 is refuted (O11); so is one whose final comparison must hold for every
   test in the divisor-threshold class of §4.7 (O12); so is a certificate of the form (2)–(3) of
   §4.9 with `g+s_h(R)\le(1-\delta)D_N` (O13); and so is a separated approximation whose error is
   charged as in (6)–(8) of §4.10 with `k\ge\delta m` (O14).

The local facts listed in §6.5 are available inputs for families 1, 2 and 5.

An argument that stays inside the price calculus alone is ruled out by O1, O2, O5, O10 and O11.

### 6.3 Negative resolution: what a no-go must cover

A negative resolution must be a theorem about **this fixed normalized interface**: the array `b` of
§3, its score, its price, its sector identity `\sum_{k,h}b((k,h),e_B)=\varphi(N)T^\times(N)` and its
pressure statement. It must cover the admissible inputs of §6.2, or a clearly delimited sub-class whose
interface is stated — not merely another named majorant, since §4 already refutes six such
classes (§4.1, §4.2, §4.5, §4.7, §4.9, §4.10).

A useful shape would be: *for the encoding of §3, no functional of the pressure, the score, the
placements, the label view and the encoding's own arithmetic data, together with an input of the
stated kind, can bound `|T^\times(N)|` by `o(N)` uniformly in `N`.* Anything weaker closes a route,
not this node.

For this round the no-go must reach beyond the comparison requirements of §4.7, §4.9 and §4.10. None of
those rounds restricts the use of arithmetic data outside its requirement, so a negative resolution must
state the interface of any such data — for instance the values of `F` and `G`, the signs of the `x_k`,
the arithmetic of `N`, or other side information about the fixed array — and must cover it. A no-go whose
interface is again "a comparison valid throughout a class of multipliers", or "a certificate of the
form (2)–(3) of §4.9", or "a separated approximation whose error is charged as in (6)–(8) of §4.10",
closes a fifth subclass, not this node.

The third and fourth rounds also record a limit on what an unrestricted no-go can be: the allowed data
determine the scalar `T^\times(N)` to arbitrary precision, so a lower bound for all sound numerical upper
bounds would have to address the actual size of that scalar. A no-go that avoids this must delimit its
class explicitly, and the statement must say what remains outside it. The fourth round adds a second
witness to that limit: its interface already allows arbitrary signed cancellation between the
approximation at the actual input and the signed part of its identity, and the escapes it lists — a
central-only error charge, cancellation against the signed part, other information rules, or no
approximation at all — are exactly the places where a further class would have to be stated.

### 6.4 What is not admissible

* The direct signed estimate `T^\times(N)=o(N)`, and the equivalent balance `S_N=A_N+o(N)` of §4.3:
  these are the target, not a reduction.
* Any change of the encoding, the score, the price or the normalization: those belong to the
  alternative-interface problem, not here.
* A free choice of the encoding's own data to satisfy a hypothesis (§7, N1).
* "Distinguishing information" that is `T^\times(N)` itself, or any statement equivalent to the
  estimate: the central sector sum, the balance `S_N=A_N+o(N)`, or a hypothesis whose truth at the
  all-ones input is exactly the estimate. The second-round corollary covers premises shared across the
  admitted multipliers; a premise that singles out the all-ones input must still satisfy §7, N2. The
  third- and fourth-round corollaries cover, for certificates of the form (2)–(3) of §4.9 and of the
  form (6)–(8) of §4.10, every auxiliary premise true on all sufficiently large targets, including
  premises specific to the all-ones input.
* A conditional proof of the estimate under a named conjecture about the distribution of primes — for
  instance the Elliott–Halberstam conjecture, alone or together with a Möbius-twisted variant (§6.6).
  Such a proof is a conditional proof of the Item 162 target, not a bridge for this node: it uses
  neither the normalized encoding of §3 nor the pressure statement of §3.3.

### 6.5 Available checked local inputs (informative)

The following elementary facts are already machine-checked and may be cited without re-proof. They
are not part of the calculus of §2, and they do not by themselves give a bridge: O2 and O6 still
apply, and none of them bounds a signed sum. They are stated here in plain mathematics so that this
document stays self-contained. The declarations live in `openai/math` at Lean v4.34.1 with Mathlib
`d13f23b723b8`, not in the 4.36.0 port, and nothing has been imported across the two.

**(L1) Prescribed finite valuations.** Let `R` be a Dedekind domain that is a principal ideal ring,
with fraction field `K`. Let `f` assign to every height-one prime `v` of `R` a nonzero value, with
`f(v)=1` for all but finitely many `v`. Then there is `b\in K^\times` with `v(b)=f(v)` for every `v`.
(`OAI.RingTheory.DedekindDomain.HeightOneSpectrum.exists_prescribed_valuations`)

**(L2) Prescribed absolute values at every finite place.** Let `K` be a number field whose ring of
integers is a principal ideal ring. Suppose each prescribed value `f(v)` is attained at the finite
place `v` by some unit of `K`, and `f(v)=1` for all but finitely many `v`. Then a single unit
`x\in K^\times` attains all of them. The values may also be supplied by nonzero elements of the
completions.
(`OAI.NumberTheory.FinitePrime.exists_prescribed_absoluteValues`,
`OAI.NumberTheory.FinitePrime.exists_prescribed_completion_norms`)

**(L3) Simultaneous `p`-adic approximation over `\mathbb Q`.** Given `x_p\in\mathbb Q_p` with
`\|x_p\|\le1` for almost all primes `p`, there is `q\in\mathbb Q` with `\|q-x_p\|\le1` for every `p`.
Given also units `u_p\in\mathbb Q_p^\times` with `\|u_p\|=1` for almost all `p`, there is
`q\in\mathbb Q` with `\|(q-x_p)/u_p\|\le1` for every `p`.
(`OAI.NumberTheory.Padics.exists_rat_forall_norm_sub_le_one`,
`OAI.NumberTheory.Padics.exists_rat_forall_norm_sub_div_le_one`)

**(L4) One-prime approximation.** For `x\in\mathbb Q_p` and `\varepsilon>0` there is `r\in\mathbb Q`
with `\|x-r\|<\varepsilon` and `\|r\|_q\le1` for every prime `q\ne p`. A rational number of norm at
most one at every finite prime is an integer.
(`OAI.NumberTheory.Padics.exists_rat_norm_sub_lt`,
`OAI.NumberTheory.Padics.exists_intCast_of_forall_norm_le_one`)

**(L5) Integral coordinates.** Let `K` be a valued field with valuation ring `R`. Every nonzero finite
tuple over `K` can be scaled by a unit so that all entries lie in `R` and one entry equals `1`.
(`OAI.RingTheory.Valuation.exists_integral_coordinates`)

### 6.6 The conditional landscape (informative)

A route that does not belong to this node remains open: a conditional proof of the
estimate under a named distributional conjecture. The published result is Huang and Li, "On the
connection between the Goldbach conjecture and the Elliott–Halberstam conjecture" (arXiv:2005.03811):
the binary Goldbach conjecture for sufficiently large even integers follows if the Elliott–Halberstam
conjecture and a variant of it twisted by the Möbius function both hold, with the sum of their levels
of distribution exceeding 1. Their Theorem 1.1 gives, for even `N`,

```latex
r(N)=\sum_{n<N}\Lambda(n)\Lambda(N-n)
\ \ge\ \mathfrak S(N)N\bigl(1-\mathcal A_N\bigr)
   +O_{A,\theta}\!\left(\frac{N}{(\log N)^A}\right)
```

under `EH(N^\theta(\log N)^{2A+8})` and `EH_\mu(N^{1-\theta})` for some `0<\theta<1`. Since
Bombieri–Vinogradov supplies the classical input unconditionally, a twisted level above `1/2`
suffices. Elliott–Halberstam alone is not known to imply the binary Goldbach conjecture: it concerns
primes in single residue classes and respects the parity barrier.

Two consequences for this node. First, such a result is a conditional proof of the **Item 162 target**,
not a bridge for the fixed normalized encoding: it uses neither the array `b` of §3 nor the pressure
statement of §3.3. Second, it is not available as a hypothesis `H` under §7 as written, because N3
requires `H` to be true at `N` or proved, and these are conjectures. If a reduction to a named
conjecture is wanted as a deliverable, it is a new shape and belongs to Item 162.

---

## 7. The deliverable

Deliver exactly one decisive theorem `(T)` in one of the shapes of §0, together with:

* **(V)** the verdict table, one row per route, each row being "delivered", "refuted" or "reduced to
  ⟨explicit obligation⟩", each verdict justified by a corollary of `(T)`;
* **(P)** the explicit list of what remains open; a partial result must be reported as partial,
  naming the route it partially settles, the exact class it covers, and the remaining obligation.

For a conditional reduction `(T-cond)`, the hypothesis `H` must satisfy all of:

* **(N1)** `H` is not freely satisfiable by a choice of the encoding's own data (score, placements,
  label view). Here the score, the placements and the label view are **fixed** by §3, so a hypothesis
  that could be arranged by changing them is not available at all.
* **(N2)** `H` is not equivalent to the estimate. In particular the balance `S_N=A_N+o(N)` of §4.3 is
  the estimate and is therefore not admissible as `H`.
* **(N3)** `H` is strictly weaker than the target, and is itself true at `N` or is proved.
* **(N4)** `H` is not invariant under the coefficient rescalings of O2.
* **(N5)** `H` is uniform in `N` in the sense of the problem (all sufficiently large even `N`), with
  the thresholds of the counting half (§2.5) controlled. The pressure statement of §3.3 is stated for
  `\ell=\log N\ge10^{40}`; a bridge must be compatible with that threshold or state its own.

A hypothesis shared across the admitted multipliers of §4.7 is already covered by the second-round
corollary and is therefore not available. A hypothesis that distinguishes the all-ones input from the
two witnesses of §4.7 is admissible only if it satisfies N2 in particular: it must not be the estimate,
or an equivalent.

The third and fourth rounds cover, for certificates of the form (2)–(3) of §4.9 and of the form
(6)–(8) of §4.10 respectively, every auxiliary premise true on all sufficiently large targets,
including premises specific to the all-ones input. What remains is a premise outside the four closed
classes — outside the multiplier classes of §4.5 and §4.7, outside the certificate class of §4.9, and
outside the error-charge class of §4.10 — that satisfies N1–N5.

**Depth over coverage.** One deep theorem is worth more than several shallow attempts.

---

## 8. Hygiene and acceptance

* **The price must exist or be constructed.** The pressure statement of §3.3 uses one fixed price over
  the trivial absolute value; any further statement that quantifies over prices must either instantiate
  one or say explicitly that it is conditional on its existence.
* **No hidden choice that changes the mathematics.** The encoding, score, price and normalization are
  fixed by §3; a bridge may not alter them, and a contraction obtained by rescaling the coefficients
  does not count (O2).
* **Uniformity in `N`** must be accounted for explicitly, including the eventual thresholds of the
  counting half and the `\ell\ge10^{40}` threshold of §3.3.
* **Statement discipline.** State exactly what is proved, with the hypotheses visible. Do not claim a
  Type-II estimate unless it is actually proved; a bridge that beats Cauchy–Schwarz only conditionally
  must say so.
* **Numerics.** Any numerical claim must be reproducible and labelled as evidence, not proof.
* **External inputs.** A fact from §6.5 may be cited only with its plain-mathematics statement
  restated. Those declarations are checked in `openai/math` (Lean v4.34.1, Mathlib `d13f23b723b8`),
  not in the 4.36.0 port, so a solution must not depend on an import across the two.

---

## 9. Notation and glossary

| symbol | meaning |
|---|---|
| `N` | even integer, the additive target |
| `\ell=\log N` | logarithm of the target |
| `U=\lfloor N^{1/5}\rfloor` | cutoff |
| `a_m=\sum_{d\mid m,\,d>U}\mu(d)` | truncated Möbius weight |
| `T(N)`, `T^\times(N)`, `R_N` | Type-II sum, its unit-restricted part, the non-unit remainder |
| `D_\chi`, `P_\chi` | character sums of §1.1 |
| `F`, `G`, `B` | first leg, second leg, and the support of the second leg (§1.2) |
| `x_k=F(k)G(k)` | the summand of `T^\times(N)` |
| `s_N(k)` | the part of `k` supported on primes at most `U` |
| `W_N`, `A_N`, `S_N` | the witness set, its mass, and the complementary signed sum (§4.3) |
| `D_h(w)`, `V_h(\tau)` | the two refuted majorant classes (§4.1, §4.2) |
| `v` | nonarchimedean absolute value on the coefficient field `K` |
| `w(S)` | Gaussian mean width of a finite site set |
| `\operatorname{soft}` | LogSumExp direct-sum aggregation at width `w` |
| `a(l,d)`, `\sigma(d)` | coefficient and score of a graded array |
| `S_{a,n,d}` | sector tensor at `n` copies and total degree `d` |
| `\mathrm{cost}`, `\mathrm{rate}`, `P` | price of a sector, `(cost+score)/n`, supremum of rates over nonzero sectors |
| `e_A` | the degree atom of the nonempty subset `A\subseteq\Omega` |
| `\mathrm{scale}_c a` | the array with all coefficients multiplied by `c` |
| `\mathcal L_h(u)` | the tested sector functional `\sum_{z\in B^h}u(z)\prod_i x_{z_i}` (§4.5) |
| `\mathcal V_{N,h}` | the class of uniform tests defined by (1) and (3) (§4.5) |
| `\mathcal R_{N,h}(\kappa)` | `\sup_{v\in\mathcal V_{N,h}}\lvert\mathcal L_h(1+\kappa v)\rvert^{1/h}` (§4.5) |
| `\mathfrak S(N)` | the singular series of §4.5 |
| `Q_N` | `\sum_{k\in B}\mathbf 1_{\mathbb P}(k)\log k\,G(k)`, the prime-pair term (§4.5) |
| `\mathcal D`, `\mathcal D_0` | the divisor-index set of the comparison, and its free part (§4.7) |
| `P`, `Q`, `\mathcal B_0` | the prime intervals, and the integers divisible by some `pq` with `p\in P`, `q\in Q` (§4.7) |
| `\mathcal S_N` | `\{k\in B:N-k\ \mathrm{prime},\ k\in\mathcal B_0\}` (§4.7) |
| `E` | the labels whose values the comparison may read exactly (§4.7) |
| `W`, `R_d` | the balanced weight `A_1A_2`, and the slice difference `W(dt)-W(d)` (§4.8) |
| `\rho`, `\omega`, `\delta` | `\min(\delta,\omega)/5`, the window radius, and the index-budget exponent (§4.7–§4.8) |
| `\mathcal P_N(x,y)` | the sector as a polynomial in the prime-logarithm variables (§4.9) |
| `\Pi` | the projection onto bidegree `(h,h)` after deleting the `y`-variables outside `\mathcal C\setminus E` (§4.9) |
| `\Gamma(J)` | the projective tensor norm of the remainder `J` (§4.9) |
| `D_N`, `s_h(R)` | `\pi(N/(2U))`, and the rank budget in units of `b_h` (§4.9) |
| `\mathcal C` | the set of labels used by the third-round substitution (§4.9) |
| `M_{qr}`, `M^{[t]}` | the one-copy real table of the sector, and its `t`-th tensor power collected by multisets (§4.10) |
| `C`, `m=b_t(d)` | the selected rectangle of `M^{[t]}`, and its number of rows (§4.10) |
| `D_*`, `\lambda_\alpha` | the diagonal matrix of row masses of `C`, and its entries (§4.10) |
| `P(x,y)`, `\Phi(x,y)` | the separated base, and its `j`-th power (§4.10) |
| `R`, `g`, `b` | the rank of the correction, the number of real messages, and the number of bits per path (§4.10; `b` is an exponent in the moment conditions of §4.5, and `b_h(t)` is the multiset count of §4.9) |
| `k`, `\rho` | `m-R-g`, and the radius of the test box (§4.10) |
| `\mathcal E`, `\mathcal E_*` | the uniform four-corner error charge, and its actual-path version (§4.10) |
| `d` (in §4.10) | the number of chosen rows `\lfloor(1-\delta)D_N\rfloor`; in §4.7 the same letter is a divisor index |
