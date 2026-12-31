# Item 173 (second round) — the bridge for the fixed normalized encoding, after the parity obstruction

**Status:** open. **Difficulty (remaining effort):** ~1.4, on a scale where 1.0 is the reference
"hard unstarted synthetic construction", ~1.2–1.5 is a harder analytic core / decisive gain, and closed
nodes are 0.

This document is self-contained: nothing outside it is needed. It states the arithmetic target, the
calculus in compressed form, **the fixed encoding and its pressure statement**, what is already
established for that encoding, the general obstructions, the problem itself, the admissible inputs, the
deliverable and the hygiene conditions. All formulas are in plain mathematics; no external references
are needed.

A first round of this problem established a parity obstruction for a specified class of uniform tests
(§4.5) and, as a by-product, an almost-all estimate for `T^\times(N)` with a logarithmic saving
(§4.6). Both are recorded in §4 and are to be treated as given; neither resolves the problem. This
round asks for a resolution of what remains.

Changes from the first-round statement (`PROBLEM-173.md`):

* §4 is now "what is already established", with the two first-round results added as §4.5 and §4.6.
* §5 gains **O11**, the parity obstruction for the class of §4.5.
* §6.2(6) records the subclass that is now closed.
* §6.5 is new: elementary local facts that are already machine-checked and may be cited.
* §8 gains an external-input condition, and §9 the new notation.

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
  a clearly delimited sub-class with its interface stated). The sub-class of §6.2(6) defined in §4.5
  is already closed and need not be covered again.

A negative resolution here does **not** close the magnitude problem as a whole: other representations
of the correlation, other encodings and other cancellation rules remain open elsewhere. A positive
resolution here, with all dependencies discharged, closes it.

### The deliverable

```text
(T)  Exactly one decisive theorem, of one of the following shapes.

     (T-bridge)  The positive resolution of §0 (P).
     (T-cond)    A conditional reduction "if H then |T^×(N)| ≤ ε·N", with H explicit, checkable,
                 strictly weaker than the target, and satisfying the non-vacuity conditions
                 N1–N5 of §7.
     (T-nogo)    The negative resolution of §0 (N).

(V)  A verdict table with one row per route (construction / conditional reduction / no-go), each
     row being "delivered", "refuted", or "reduced to <explicit obligation>", each verdict justified
     by a corollary of (T).

(P)  An explicit list of what remains open. A partial result is acceptable, but it must be
     reported as partial: name the route it partially settles, the exact class it covers, and the
     remaining obligation.
```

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

The two results established in the first round are recorded in §4.5 and §4.6.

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
6. **Real-summand score bounds**, or other genuinely arithmetic input. A subclass of this family is
   now closed: a procedure whose final comparison must hold for every test in the class
   `\mathcal V_{N,h}` of §4.5 is refuted (O11).

The local facts listed in §6.5 are available inputs for families 1, 2 and 5.

An argument that stays inside the price calculus alone is ruled out by O1, O2, O5, O10 and O11.

### 6.3 Negative resolution: what a no-go must cover

A negative resolution must be a theorem about **this fixed normalized interface**: the array `b` of
§3, its score, its price, its sector identity `\sum_{k,h}b((k,h),e_B)=\varphi(N)T^\times(N)` and its
pressure statement. It must cover the admissible inputs of §6.2, or a clearly delimited sub-class whose
interface is stated — not merely another named majorant, since §4 already refutes three such
classes (§4.1, §4.2, §4.5).

A useful shape would be: *for the encoding of §3, no functional of the pressure, the score, the
placements, the label view and the encoding's own arithmetic data, together with an input of the
stated kind, can bound `|T^\times(N)|` by `o(N)` uniformly in `N`.* Anything weaker closes a route,
not this node.

### 6.4 What is not admissible

* The direct signed estimate `T^\times(N)=o(N)`, and the equivalent balance `S_N=A_N+o(N)` of §4.3:
  these are the target, not a reduction.
* Any change of the encoding, the score, the price or the normalization: those belong to the
  alternative-interface problem, not here.
* A free choice of the encoding's own data to satisfy a hypothesis (§7, N1).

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
