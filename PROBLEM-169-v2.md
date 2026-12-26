# Item 169 (second round) — the magnitude bridge, after the surviving-norm no-go

**Status:** open. **Difficulty (remaining effort):** ~1.2, on a scale where 1.0 is the reference
"hard unstarted synthetic construction" and closed nodes are 0.

This document is self-contained: nothing outside it is needed. It states the arithmetic target, the
calculus in compressed form, what is already available as input, **the no-go established in the first
round, which must not be re-derived**, the problem in its sharpened form, the remaining routes, the
deliverable and the hygiene conditions. All formulas are in plain mathematics.

A first round of this problem established that the two natural majorants — the surviving norm
`\lVert F_B\rVert_2\lVert G\rVert_2` and the compatible signed-block bounds — cannot be `o(N)`. That
result is recorded in §4 and is to be treated as given. This round asks for a resolution of what
remains.

---

## 0. What is being asked, and what counts as a solution

The route to the target estimate is a chain

* **(E) encoding** — the correlation is a sector quantity of a graded array. **Available (§3.1).**
* **(C) contraction** — a strictly contracting comparison in the sector calculus. **Available
  (§3.2).**
* **(M) magnitude bridge** — a theorem converting the pressure statement of (C) into a bound on the
  size of the correlation. **This is the present problem.** Two of its three parts are settled
  (negatively / deterministically); the third, **(M3), the construction**, is open.
* **(A) non-unit error** — a secondary error term. **Available (§3.4).**

With (E), (C) and (A) in hand, a positive (M3) completes the chain and proves the target estimate of
§1. A negative (M3) closes the route as posed, which is also a genuine result.

### The deliverable

The routes are not independent, so several separate attempts would be the wrong shape. Deliver:

```text
(T)  Exactly one decisive theorem, of one of the following shapes.

     (T-bridge)  A theorem that converts the pressure statement of §3.2 into
                 |T^×(N)| ≤ ε·N for every ε > 0 and all sufficiently large even N
                 (or directly |rawTypeII N| ≤ ε·N), uniformly in N.
     (T-cond)    A conditional reduction "if H then |T^×(N)| ≤ ε·N", with H explicit, checkable,
                 strictly weaker than the target, and satisfying the non-vacuity conditions
                 N1–N5 of §8.
     (T-nogo)    A proof, with all constants, that no bridge of a specified natural shape exists.

(V)  A verdict table with one row per route (construction / conditional reduction / no-go), each
     row being "delivered", "refuted", or "reduced to <explicit obligation>", each verdict
     justified by a corollary of (T).

(P)  An explicit list of what remains open. A partial result is acceptable, but it must be
     reported as partial: name the route it partially settles, the exact class it covers, and the
     remaining obligation.
```

**Depth over coverage.** One deep theorem is worth more than several shallow attempts.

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
`T^\times(N)` keeps only the pairs with `\gcd(N-mn,N)=1`, a bound of the shape
`|R_N|\le \tfrac{2}{\log 2}\sqrt{N}\,(\log N)^3` is available, so `|R_N|=o(N)` and the target is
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

Write `\ell=\log N` and, for a subset `A\subseteq\Omega`, `F_A=\mathbf 1_A F`.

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
`atom(s,X)` is "the whole datum at site `s`"; the **center**
`V.\mathrm{center}=V\sqcup atom(0,X)`. A function is **available at `s`** if it is constant on the
`\sim^V_s`-classes; a tensor is **pure** over `V` if it is a finite product of factors each available
at some site, times a constant.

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
layout of `V`. Consequences: the **entry bound**
`\log v(T(x))\le\mathrm{cost}(V,T)` when `V` separates;
`\mathrm{cost}(V,cT)=\log v(c)+\mathrm{cost}(V,T)`;
`\mathrm{cost}(atom(s,X),T)=\log v(T(x))` at a largest entry; under the trivial absolute value
`\mathrm{cost}(V,T)\ge0` for nonzero `T`; and for any finite family `(T_j)` supported in `s` there
is `i` with `\mathrm{cost}(V,\sum_j T_j)\le\mathrm{cost}(V,T_i)+w(s)\log(\#\{j\})`.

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
nonzero sector, `\mathrm{cost}(n,d)=n\cdot\mathrm{rate}(n,d)-\sigma(d)`. Pressure is a supremum
over *all* copy numbers and *all* total degrees with a nonzero sector.

### 2.4 The laws (all discharged)

Write `P(a)` for the pressure of `a` with respect to a fixed price. The available comparisons are:
**product** (`P(a\otimes b)=P(a)+P(b)`); **finite** (with no degree legs, pressure is the price of
the coefficient tensor in the centered label view); **reindex**; **label** (weakening the label view
cannot increase pressure); **face**; **diagonal**, **kernel**, **kernel with a copy leg** and
**degree contraction**, each of the shape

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
copy. **The budget half of the route is available.**

### 2.6 What the calculus does *not* provide

No theorem converts a pressure inequality into an inequality for a complex absolute value or a real
signed sum; the only entrywise statement is the entry bound, for a nonarchimedean `v`. There is no
integrality, house or algebraicity requirement anywhere. Prices are subadditive and monotone: they
bound magnitudes and are blind to signs. **This is the structural reason the present problem is
hard.**

---

## 3. What is already available as input

### 3.1 (E) The encodings

* **The bare encoding of the two legs.** Label set `\mathrm{Chars}(N)\sqcup\{1\}`; degree atoms
  `e_1=(1,0)`, `e_2=(0,1)`; coefficients `a(\chi,e_1)=D_\chi`, `a(1,e_1)=1`,
  `a(\chi,e_2)=\overline{P_\chi}`, `a(1,e_2)=0`, zero elsewhere; trivial label view; origin
  placements; score `0`.
* **The correlation as a single sector value.** A one-label array with the single coefficient
  `\kappa=\varphi(N)T^\times(U,N)` at the degree `e_1+e_2`, zero elsewhere, trivial label view,
  origin placements, score `0`. Its one-copy sector value at `e_1+e_2` is exactly
  `\varphi(N)T^\times(U,N)`.
* **The `n`-copy form.** For every `n`, the `n`-copy split-power form equals
  `n(n-1)\varphi(N)T^\times(U,N)` and is both a signed sum of sector values of the bare encoding and
  a single sector value of an explicit array.

### 3.2 (C) The contraction

There is an explicit transform `a\to b`. Labels are `(k,h)\in\Omega^2`; there is one row leg per
nonempty `A\subseteq\Omega`, with unit degree `e_A`; no taps; trivial label view; origin placements.
The coefficients are

```latex
a\bigl((k,h),e_\Omega\bigr)=\varphi(N)\,F(k)\,G(h),
\qquad
b\bigl((k,h),e_A\bigr)=\varphi(N)\,F(k)\,G(h)\,\mathbf 1_{k=h\in A}
\quad(\varnothing\ne A\subseteq B),
```

zero elsewhere, obtained by the `\mathbb{Z}`-valued kernel

```latex
K\bigl((k,h),d,e\bigr)=\mathbf 1_{d=e_\Omega}
\sum_{\varnothing\ne A\subseteq B}\mathbf 1_{e=e_A}\,\mathbf 1_{k=h\in A}.
```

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

For **one fixed price `p` over the trivial absolute value**, and for every even `N` with
`\ell=\log N\ge 10^{40}`,

```latex
P_p(a)=0,
\qquad
P_p(b)=\log\frac{\|F_B\|_2}{\|F\|_2}\;\le\;-\log 2 ,
```

and the one-copy sector sum of `b` at `e_B` is exactly `\varphi(N)T^\times(N)`. The upper bound is
the kernel law with `\eta=\log(\|F_B\|_2/\|F\|_2)`; the matching lower bound is the floor
`\log v(\text{coefficient})+\sigma(d)\le P` at `e_B`; the counting charge is zero because the only
contributing source total is `mn\,e_\Omega`.

The arithmetic input is the sieve theorem

```latex
\frac{\|F_B\|_2^2}{\|F\|_2^2}\;\le\;10^{15}\,\frac{(\log\ell)^2}{\ell}.
```

Numerically `\|F_B\|_2^2/\|F\|_2^2=0.304,\,0.237,\,0.180,\,0.161` at `N=10^3,10^4,10^5,10^6`.

### 3.3 The exact pressure of the (E) encoding, for every valuation

For the one-label array of §3.1, for **every** absolute value `v` and **every** price `p` over `v`,
every nonzero `n`-copy sector has cost `\log v(\kappa^n)` and rate `\log v(\kappa)`, so, when
`T^\times(U,N)\ne0`,

```latex
P_p=\log v\bigl(\varphi(N)\,T^\times(U,N)\bigr).
```

Therefore, for that array, `P_p\le-\delta` is **equivalent** to
`v(\varphi(N)T^\times(U,N))\le e^{-\delta}` — a valuation statement, not an Archimedean one. Under
the trivial valuation the pressure is exactly `0`.

### 3.4 (A) The non-unit error and the reduction

`|R_N|=o(N)`, and `T(N)=T^\times(N)+R_N` exactly, so `T(N)=o(N)\iff T^\times(N)=o(N)`.

---

## 4. The no-go established in the first round — do not re-derive

### 4.1 The theorem

For `h\ge1` and words `z\in B^h`, write `x(z)=\prod_{i=1}^h x_{z_i}`. Call two indices `k,j`
**compatible** if

```latex
|k-j|\le 10^{-12}\ell
\qquad\text{or}\qquad
s_N(k)=s_N(j),
\qquad
s_N(k)=\prod_{p\le U}p^{v_p(k)} ,
```

and two words compatible if a permutation pairs their coordinates compatibly. A **splitting** is a
finite family of weights `w_c(z)\ge0` with `\sum_c w_c(z)=1`, required to satisfy: whenever
`w_c(z)w_c(z')>0` and `x(z)x(z')<0`, the words `z,z'` are compatible. (There is no restriction on
pairs of the same sign, and the weights may depend on all the arithmetic data.) Define

```latex
D_h(w)=\left(\sum_c\left|\sum_{z\in B^h}w_c(z)\,x(z)\right|\right)^{1/h}.
```

> **Theorem (surviving norms and compatible blocks).** For every real `X` with `L=\log X\ge10^{40}`,
> at least `10^{-20}X` even integers `X<N\le2X` satisfy, simultaneously for every `h\ge1` and every
> splitting,
>
> ```latex
> \|F_B\|_2\,\|G\|_2\;\ge\;10^{-7}\,N\,\ell^{3/5},
> \qquad
> D_h(w)\;\ge\;10^{-12}\,N\,\ell^{1/5}.
> ```

In particular **the surviving norm is not `o(N)`**: on the exhibited targets the Cauchy–Schwarz
bound `|T^\times(N)|\le\|F_B\|_2\|G\|_2` is *larger* than `N`. The compatible signed-block bounds are
not `o(N)` either, even after optimizing over the blocks and over the copy number.

### 4.2 The witnesses

The proof produces, for each exhibited target `N`, a set `W_N\subseteq B` with

```latex
|W_N|\;\ge\;10^{-11}\,N\,\ell^{-9/5},
```

such that every `k\in W_N` has

* `k=mq` with `q>U` prime and `r=N-k` prime;
* `s_N(k)=m`, and `m` is squarefree with `m>U`;
* `a_m=-1`;
* `\log q,\ \log r\ge \ell/2`;
* `B\cap[k-10^{-12}\ell,\ k+10^{-12}\ell]=\{k\}`  (isolation).

Consequently `x_k=F(k)G(k)=-(\log q)(\log r)<0` for `k\in W_N`, and

```latex
A_N:=\sum_{k\in W_N}|x_k|\;\ge\;10^{-12}\,N\,\ell^{1/5}.
```

**Sign lemma.** For every `j\in B` with `s_N(j)=m` (the small-prime part of a witness), every
`n>U` dividing `j` with `\Lambda(n)\ne0` is a power of a prime greater than `U` (the small-prime part
is squarefree); hence `j/n` is a multiple of `m>U` and its divisors up to `U` are exactly those of
`m` up to `U`, so `a_{j/n}=a_m=-1`. Therefore `x_j\le0`. Together with isolation this says: every
index compatible with a witness has nonpositive sign.

From the witnesses one gets directly

```latex
\|F_B\|_2^2\;\ge\;|W_N|\,\frac{\ell^2}{4}\;\ge\;10^{-12}N\ell^{1/5},
\qquad
\|G\|_2^2\;\ge\;\frac{N\ell}{100},
```

hence `\|F_B\|_2\|G\|_2\ge10^{-7}N\ell^{3/5}`; and, since a block containing a witness word has no
term of the opposite sign, `D_h(w)^h\ge\sum_{z\in W_N^h}|x(z)|=A_N^h`, so
`D_h(w)\ge A_N\ge10^{-12}N\ell^{1/5}`. This argument works for overlapping blocks.

### 4.3 How the witnesses are built (a tool, not only an obstruction)

For completeness, since a future bridge may use this structure:

* One builds a tree of squarefree products `d=p_1\cdots p_j` of primes, starting from primes with
  `10^4<\log p_1\le2\cdot10^4`, appending at a node `d` every prime `p` with
  `\log d<\log p\le63\log d`, and stopping at `\log d\ge L/1280`. Every leaf satisfies
  `L/1280\le\log d\le L/20` and `j\ge2`.
* With `\beta=6/5` and weight `V(d)=2^j/(d(\log d)^\beta)`, the children of a node below the
  threshold have total weight at least the parent's, so
  `\sum_{\text{leaves}}2^j/d\ge10^{-10}L^{6/5}`.
* For a leaf, the divisors of `d` are ordered as
  `e_1<p_1e_1<e_2<p_1e_2<\cdots` (the growth rule gives `\log p_i>\log(p_1\cdots p_{i-1})`), so each
  pair `(e,p_1e)` is consecutive and `\sum_{f\mid d,\ f\le e}\mu(f)=\mu(e)`. Choosing `t` prime with
  `L/5-\log e-\log p_1+1<\log t\le L/5-\log e-1` makes `m=dt` satisfy `a_m=-1`, because the divisors
  of `m` up to `U` are then exactly the divisors of `d` together with `tf` for `f\mid d`,
  `f\le U/t`, and `e\le U/t<p_1e`.
* Setting `k=mq` with `q` prime in `(X/(4m),X/(2m)]` gives a pool `mathcal K` of size
  `K\ge10^{-8}XL^{-4/5}` with unique representation, and `N=k+r` with `r` prime in
  `(3X/4,3X/2]` makes `k\in B`. A second-moment argument over `N`, using two elementary Selberg
  bounds (prime pairs and primes in progressions), then yields `10^{-19}X` targets with
  `|W_N|\ge K/(100L)`.

### 4.4 The necessary cancellation, and why it is not a hypothesis

Write

```latex
S_N:=\sum_{j\in B\setminus W_N}x_j .
```

Since `x_k<0` on `W_N`,

```latex
T^\times(N)=S_N-A_N .
```

Hence `T^\times(N)=o(N)` is **equivalent** to

```latex
S_N=A_N+o(N)\qquad\text{uniformly in the dyadic interval},
```

with `A_N\ge10^{-12}N\ell^{1/5}`. So on the exhibited targets the positive part of the sum over
`B\setminus W_N` must cancel the negative witness mass to within `o(N)`.

**This condition cannot be used as the hypothesis `H` of a conditional reduction**: it is the
estimate itself, and would violate condition N2 of §8.

---

## 5. The problem, in sharpened form

### 5.1 What a bridge must now do

A bridge is a theorem turning the pressure statement of §3.2 into

```latex
|T^\times(N)|\le\varepsilon N
\qquad\text{for every }\varepsilon>0\text{ and all sufficiently large even }N,
```

or directly into `|T(N)|\le\varepsilon N`. It must be uniform in `N`, it must be tied to the
**normalized** encoding of §3.2 (whose sector sum is exactly `\varphi(N)T^\times(N)`), and it must
carry content beyond the pressure.

The two obvious ways of producing such a bound are now closed:

* the surviving norm `\lVert F_B\rVert_2\lVert G\rVert_2` is not `o(N)` (§4.1);
* the compatible signed-block majorants are not `o(N)` (§4.1), even optimized over blocks and copy
  number.

So a bridge must beat both. The remaining routes are:

* **(R2) A second Archimedean size input combined with a divisibility/valuation input.** The
  framework supplies the valuation side (`\log v(u)` in the diagonal and contraction laws); it does
  not supply the Archimedean side. The two budgets must sit on **two different objects** (O6), and
  any requirement that `T^\times(N)` be algebraic is at Schanuel level (O7).
* **(R3) A different encoding** whose pressure is computable and negative and whose sector value is
  exactly `\varphi(N)T^\times(N)`. Note that the encoding whose contraction is known is the one of
  §3.2, and that the separate-prime-output family is closed negatively (O10).
* **(R4) A direct signed estimate** of `\sum_{k\in B}x_k`, i.e. of the Type-II estimate itself. This
  is the target rather than a reduction; it is listed for completeness. The witness structure of
  §4.2–§4.3 is a concrete handle: any such estimate must confront the isolated negative witnesses and
  the balance `S_N=A_N+o(N)`.
* **(R5) A no-go for a broader class** than the two refuted majorants — for instance sign-aware
  majorants with a different compatibility relation, or any bridge at all for the encoding of §3.2.

### 5.2 What a bridge must not do

* It must not consume only the pressure inequality on a scale-closed class (O1), nor rely on a
  magnitude-sensitive valuation alone (O2).
* It must not be a transport-invariant predicate on the weight class (O3), nor stable under sparse
  rational changes of the prime weights (O4).
* It must not rely on prices to see signs (O5).
* It must not use the balance `S_N=A_N+o(N)` as a hypothesis (N2).

---

## 6. What is already established as an obstruction — do not re-derive

**O1 — no bridge on a scale-closed class under the trivial valuation.** Under the trivial valuation,
for every `c\ne0`,

```latex
P(\mathrm{scale}_c a)=P(a),
\qquad
S_{\mathrm{scale}_c a,n,d}=c^n\,S_{a,n,d},
```

so on a class closed under nonzero scaling no statement
"`P(a)\le-\delta\Rightarrow|S_{a,n,d}(z)|\le B`" can hold. The escape is a **normalization**; the
encoding of §3.2 is normalized.

**O2 — a magnitude-sensitive valuation alone does not supply the bridge.** For **every** `v` and
every price `p` over `v`,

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
`p`-adic and the Archimedean budget on two different objects.

**O7 — algebraicity is at Schanuel level.** The standard repair keeps the logarithmic weights
outside the coordinates: replace `D_\chi,P_\chi` by algebraic-integer sums `A_\chi(r),B_\chi(s)` and
reinsert the weights by a compatible polarization.

**O8 — the Archimedean candidate is not a candidate.** No price exists over the complex modulus.

**O9 — the obvious encodings cannot contract for valuation reasons.** For an array with trivial
label view, origin placements and zero score, every nonzero sector has cost `0` under the trivial
absolute value, so its pressure is exactly `0`; and for every `v` and every price,
`\log v(a(l,d))+\sigma(d)\le P_p(a)`.

**O10 — the surviving norm and the compatible signed-block bounds are refuted.** This is the content
of §4: on a positive proportion of even `N` in every sufficiently large dyadic interval,
`\lVert F_B\rVert_2\lVert G\rVert_2\ge10^{-7}N\ell^{3/5}` and `D_h(w)\ge10^{-12}N\ell^{1/5}` for
every `h` and every splitting. In particular the route "Cauchy–Schwarz on the surviving support,
with the exact contraction factor" cannot give `o(N)`.

---

## 7. Candidate routes and escape hatches

1. **A second Archimedean size input combined with a divisibility/valuation input** (R2), respecting
   O6 and O7.
2. **A different encoding** whose pressure is computable and negative (R3).
3. **A direct signed estimate** (R4), using the witness structure of §4.2–§4.3 as a handle.
4. **A broader no-go** (R5): sign-aware majorants with a different compatibility relation, or any
   bridge for the encoding of §3.2.
5. **An exact evaluation** through the wire law, in an encoding whose pressure is computable — noting
   that the wire value is nonnegative.
6. **A different coefficient field and valuation**, with the prime-power repair of O7.

**Escape hatches**, unchanged: arguments using `e^{\ell_p}=p`, rational approximations to logarithms,
an embedding-tied price, real-summand score bounds, or other arithmetic input. An argument that stays
inside the price calculus alone is ruled out by O1, O2, O5 and O10.

---

## 8. The deliverable

Deliver exactly one decisive theorem `(T)` in one of the shapes of §0, together with:

* **(V)** the verdict table, one row per route, each row being "delivered", "refuted" or "reduced to
  ⟨explicit obligation⟩", each verdict justified by a corollary of `(T)`;
* **(P)** the explicit list of what remains open; a partial result must be reported as partial,
  naming the route it partially settles, the exact class it covers, and the remaining obligation.

For a conditional reduction `(T-cond)`, the hypothesis `H` must satisfy all of:

* **(N1)** `H` is not freely satisfiable by a choice of the encoding's own data (score, placements,
  label view).
* **(N2)** `H` is not equivalent to the estimate. In particular the balance `S_N=A_N+o(N)` of §4.4 is
  the estimate and is therefore not admissible as `H`.
* **(N3)** `H` is strictly weaker than the target, and is itself true at `N` or is proved.
* **(N4)** `H` is not invariant under the coefficient rescalings of O2.
* **(N5)** `H` is uniform in `N` in the sense of the problem (all sufficiently large even `N`), with
  the thresholds of the counting half (§2.5) controlled.

**Depth over coverage.** One deep theorem is worth more than several shallow attempts.

---

## 9. Hygiene and acceptance

* **The price must exist or be constructed.** If a statement quantifies over prices, either
  instantiate one or say explicitly that the statement is conditional on its existence.
* **No hidden choice that changes the mathematics.** A score chosen so that a score inequality holds
  by definition does not count; a contraction obtained by rescaling the coefficients does not count
  (O2).
* **Uniformity in `N`** must be accounted for explicitly, including the eventual thresholds of the
  counting half. The contraction of §3.2 and the no-go of §4 are stated for `\ell=\log N\ge10^{40}`;
  a bridge must be compatible with that threshold or state its own.
* **Statement discipline.** State exactly what is proved, with the hypotheses visible. Do not claim
  a Type-II estimate unless it is actually proved; a bridge that beats Cauchy–Schwarz only
  conditionally must say so.
* **Numerics.** Any numerical claim must be reproducible and labelled as evidence, not proof.

---

## 10. Notation and glossary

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
| `W_N`, `A_N`, `S_N` | the witness set, its mass, and the complementary signed sum (§4) |
| `D_h(w)` | the compatible signed-block majorant at `h` copies (§4.1) |
| `v` | nonarchimedean absolute value on the coefficient field `K` |
| `w(S)` | Gaussian mean width of a finite site set |
| `\operatorname{soft}` | LogSumExp direct-sum aggregation at width `w` |
| `a(l,d)`, `\sigma(d)` | coefficient and score of a graded array |
| `S_{a,n,d}` | sector tensor at `n` copies and total degree `d` |
| `\mathrm{cost}`, `\mathrm{rate}`, `P` | price of a sector, `(cost+score)/n`, supremum of rates over nonzero sectors |
| `e_A` | the degree atom of the nonempty subset `A\subseteq\Omega` |
| `\mathrm{scale}_c a` | the array with all coefficients multiplied by `c` |
