# Hypothesis C — a directional spectral bound for the Li–Liu operator

**Status:** open. **Difficulty (remaining effort):** ~1.4 on the ATG scale, where 1.0 is the reference
"hard unstarted synthetic construction", 1.2–1.5 is a harder analytic core / decisive gain, 2–3 is
breakthrough-level, and closed nodes are 0.

This document is self-contained: nothing outside it is needed. It states the arithmetic target, the
Li–Liu construction (the exact odd-character projection, the arithmetic residual, the Hardy-space
operator, the spectral function and its zero–norm dictionary), the hypotheses S and R and the state of
S, **Hypothesis C**, what is already verified, the problem, the deliverable, the requested topic map
and the hygiene conditions. All formulas are in plain mathematics.

Sources: J. Li and J. Liu, "A conditional proof of the Goldbach conjecture" (Shandong University,
2026-11-13), and the Goldbach platform's `li-liu-spectral` route (its task files and the feasibility
study of 2026-12-02). Where a statement is the platform's own formulation rather than the paper's, it
is marked as such.

---

## 0. What is being asked, and what counts as a solution

The chain is:

* **(P) projection** — the weighted Goldbach correlation is exactly the diagonal moment minus a sum of
  squares over odd characters. **Verified.**
* **(Q) quadratic form** — the signed error `c_\phi\mathfrak S(N)-G(N)` is exactly
  `\langle T_Nv_N,v_N\rangle` for a compact self-adjoint operator `T_N` on a Hardy space and a vector
  `v_N` of uniformly bounded norm. **Verified modulo the analytic input.**
* **(N) norm bound** — `|G(N)-c_\phi\mathfrak S(N)|\ll_\phi\|T_N\|`. **Verified.**
* **(C) the spectral input** — a bound on `\|T_N\|`, or on the positive part of `T_N` in a fixed
  direction. **This is the present problem.**
* **(R) prime-power removal** — a positive lower bound for `G(N)` gives `\gg_\phi N/(\log N)^2`
  ordered representations `N=p_1+p_2` with both primes in `[N/3,2N/3]`. **Verified.**

The paper supplies (C) by Hypothesis S or Hypothesis R. The platform's audit has refuted S in its
universal reading (§5.3), and the route now works on its own candidate, Hypothesis C, stated in §6.

### The two resolutions

* **(T-yes) Positive resolution.** A proof of Hypothesis C (§6.2) with all constants, under GRH(N) for
  every sufficiently large even `N`, for the frozen weights and threshold of §6.1.
* **(T-no) Negative resolution.** A refutation of Hypothesis C: arbitrarily large eligible even `N`
  for which every unit vector in the frozen real plane satisfies
  `\langle(T_N-tI)_+v,v\rangle>\mathfrak S(N)/4` with `t=\mathfrak S(N)/(4U)`.
* **(T-cond) Conditional reduction.** A theorem "if `H` then C", with `H` explicit, checkable,
  strictly weaker than C, and not freely satisfiable by a choice of the frozen data.

### The deliverable

```text
(T)  Exactly one decisive theorem, of one of the shapes (T-yes), (T-no), (T-cond).

(V)  A verdict table with one row per route (proof / refutation / conditional reduction), each
     row being "delivered", "refuted", or "reduced to <explicit obligation>", each verdict
     justified by a corollary of (T).

(P)  An explicit list of what remains open. A partial result is acceptable, but it must be
     reported as partial: name the route it partially settles, the exact statement it covers, and
     the remaining obligation.

(M)  A topic map in the ATG.json format (§9): a JSON tree splitting the problem into sub-topics,
     with a status and a difficulty for every node.
```

**Depth over coverage.** One deep theorem is worth more than several shallow attempts.

---

## 1. The arithmetic target

### 1.1 The weighted correlation and the singular series

Fix a nonzero `\phi\in C_c^\infty(\mathbb R)` supported in `[1/3,2/3]`, with `0\le\phi\le1` and
`\phi(u)=\phi(1-u)`. Put

```latex
c_\phi=\int_0^1\phi(u)^2\,du>0,
\qquad
\mathfrak S(N)=2C_2\prod_{\substack{p\mid N\\ p>2}}\frac{p-1}{p-2},
\qquad
C_2=\prod_{p>2}\left(1-\frac{1}{(p-1)^2}\right).
```

For even `N\ge4`, the **weighted Goldbach correlation** is

```latex
G(N)=\frac1N\sum_{\substack{n+m=N\\(nm,N)=1}}
   \Lambda(n)\Lambda(m)\,
   \phi\!\left(\frac nN\right)\phi\!\left(\frac mN\right).
```

The sum runs over ordered pairs of positive integers. The expected main term is
`c_\phi\mathfrak S(N)`.

### 1.2 The exact odd-character projection (verified)

Let `X_N^-` be the set of odd characters modulo `N`, including imprimitive characters, extended by
`0` at nonunits, and write `\Phi(u)=\sqrt u\,\phi(u)`. Then, unconditionally and as a finite identity,

```latex
G(N)=D(N)-P(N),
```

where

```latex
D(N)=\frac1N\sum_{(n,N)=1}\Lambda(n)^2\,\phi\!\left(\frac nN\right)^2,
\qquad
P(N)=\frac{2}{\varphi(N)}\sum_{\chi\in X_N^-}|P_\chi|^2,
\qquad
P_\chi=\frac1{\sqrt N}\sum_{n\ge1}\Lambda(n)\chi(n)\phi\!\left(\frac nN\right).
```

This is Lemma 3.1 of the paper. The Goldbach correlation is the diagonal minus a **sum of squares**,
so a lower bound for `G(N)` is an upper bound for a non-negative quantity.

### 1.3 The prime-power removal (verified)

If `G(N)\ge c\,\mathfrak S(N)` for all sufficiently large even `N`, then for some `c'>0` the number of
ordered representations `N=p_1+p_2` with both primes in `[N/3,2N/3]` is at least
`c'\,\mathfrak S(N)\,N/(\log N)^2`. Every term of `G(N)` is non-negative; a true prime pair
contributes `\Lambda(p)\Lambda(q)\phi\phi\le(\log N)^2`, and the terms containing a proper prime power
contribute `O((\log N)^2/\sqrt N)=o(\mathfrak S(N))`.

---

## 2. The analytic kernels

For `\Re s,\Re z>1/2` define the **character kernel**

```latex
P_N(s,z)=\frac{2}{\varphi(N)}\sum_{\chi\in X_N^-}
   \frac{L'}{L}\!\left(\tfrac12+s,\chi\right)
   \frac{L'}{L}\!\left(\tfrac12+z,\overline\chi\right).
```

Write `w=s+z` and use the Mellin convention
`\widetilde\Phi(s)=\int_0^\infty\Phi(u)u^{s-1}\,du`. Mellin inversion gives, unconditionally for
`\sigma>1/2`,

```latex
P(N)=\frac{1}{(2\pi i)^2}\int_{(\sigma)}\!\!\int_{(\sigma)}
   N^{s+z}\widetilde\Phi(s)\,\overline{\widetilde\Phi(z)}\,P_N(s,z)\,ds\,dz .
```

The **diagonal series** and the **Beta model** are

```latex
D_N(w)=\sum_{\substack{n\ge1\\(n,N)=1}}\frac{\Lambda(n)^2}{n^{1+w}},
```

```latex
K_N(s,z)=N^{-s-z}\mathfrak S_N(s+z)K_-(s,z),
\qquad
\mathfrak S_N(w)=\sum_{k\ge1}\frac{\mathfrak S(kN)}{k^w}
   =\mathfrak S(N)\zeta(w)\mathcal P_N(w),
```

```latex
K_-(s,z)=B\!\left(\tfrac12-s,s+z\right)
        +B\!\left(\tfrac12-z,s+z\right)
        -B\!\left(\tfrac12-s,\tfrac12-z\right),
```

with `B` Euler's beta function and
`\mathcal P_N(w)=\prod_{p>2,\ p\nmid N}\bigl(1+(p^{-w}-1)/(p-2)\bigr)`. The model continues to
`0<\Re s,\Re z<3/2` as

```latex
K_N(s,z)=\mathfrak S(N)\left(\frac{\pi}{N}\right)^{s+z}
   \mathcal P_N(s+z)\,\zeta(1-s-z)\,X_1(s)X_1(z),
\qquad
X_1(s)=\frac{\Gamma\!\left(\frac{3/2-s}{2}\right)}
              {\Gamma\!\left(\frac{3/2+s}{2}\right)} .
```

The **arithmetic residual** is

```latex
E_N(s,z)=P_N(s,z)-D_N(s+z)-K_N(s,z).
```

Under GRH(N) it is holomorphic on `0<\Re s,\Re z<3/2`, and the three Mellin evaluations give

```latex
G(N)=c_\phi\mathfrak S(N)
-\frac{1}{(2\pi i)^2}\int_{(\sigma)}\!\!\int_{(\sigma)}
   N^{s+z}\widetilde\Phi(s)\,\overline{\widetilde\Phi(z)}\,E_N(s,z)\,ds\,dz .
```

---

## 3. The operator

### 3.1 The Hardy strip and the operator

Set

```latex
\alpha_N=\frac1{\log N},\qquad \beta=\frac18,\qquad
\sigma_*=\frac19,\qquad \Delta_N=\beta-\alpha_N,
```

```latex
S_N=\{s:\alpha_N<\Re s<\beta\},\qquad
H_N=H^2(S_N),\qquad
\Gamma_N=(\alpha_N+i\mathbb R)\cup(\beta+i\mathbb R),
```

with inner product `\langle h,g\rangle_{H_N}=\int_{\Gamma_N}h(s)\overline{g(s)}\,|ds|`. The operator
is

```latex
(T_Nh)(s)=\int_{\Gamma_N}
   \frac{E_N(s,\overline z)}{(1+s)(1+\overline z)}\,h(z)\,|dz| .
```

**Proposition 5.3.** The weighted residual kernel is Hermitian, holomorphic near the closed strip in
each holomorphic coordinate, and belongs to `L^2(\Gamma_N\times\Gamma_N)`. Hence `T_N` is compact,
self-adjoint and Hilbert–Schmidt, with

```latex
\sum_j\mu_j(N)^2=\|T_N\|_{\mathrm{HS}}^2
=\int_{\Gamma_N}\!\!\int_{\Gamma_N}
  \frac{|E_N(s,\overline z)|^2}{|1+s|^2|1+\overline z|^2}\,|ds|\,|dz|,
\qquad
\|T_N\|=\sup_j|\mu_j(N)| .
```

**Proposition 5.4.** The evaluation vector at `z\in S_N` is

```latex
k_z(s)=\frac{1}{4\Delta_N}\,
   \csc\!\left(\frac{\pi(s+\overline z-2\alpha_N)}{2\Delta_N}\right),
\qquad
h(z)=\langle h,k_z\rangle_{H_N},
```

and `\langle T_Nk_z,k_s\rangle=E_N(s,\overline z)/[(1+s)(1+\overline z)]`.

### 3.2 The exact quadratic-form identity

For an interior line `\alpha_N<\sigma\le1/9`, define

```latex
\ell_N(h)=\frac{1}{2\pi i}\int_{(\sigma)}
   N^s\,\widetilde\Phi(s)\,(1+s)\,h(s)\,ds .
```

Put `V(u)=\Phi(u)-u\Phi'(u)`, so that `\widetilde V(s)=(1+s)\widetilde\Phi(s)`. The Riesz vector
`v_N` of `\ell_N` satisfies `\ell_N(h)=\langle h,v_N\rangle` and

```latex
Q_N:=\|v_N\|^2=\frac{1}{2\pi}\int_0^\infty
  \frac{(Nu)^{2\alpha_N}|V(u)|^2}{1+(Nu)^{-2\Delta_N}}\,\frac{du}{u}
  \;\le\;\frac{e^2}{2\pi}\int_0^\infty|\Phi(u)-u\Phi'(u)|^2\,\frac{du}{u}
  \;\ll_\phi 1 .
```

The exact identity is

```latex
c_\phi\mathfrak S(N)-G(N)=\langle T_Nv_N,v_N\rangle .
```

### 3.3 The master estimate

Cauchy–Schwarz gives

```latex
|G(N)-c_\phi\mathfrak S(N)|
\;\le\;Q_N\,\|T_N\|
\;\ll_\phi\;\|T_N\| .
```

Thus a bound on the operator norm controls the error in the weighted Goldbach count.

---

## 4. The spectral function and the zero–norm dictionary

### 4.1 The spectral product

With

```latex
\delta_N=\sqrt{\frac{\mathfrak S(N)}{N}}\,(\log N)^{3/2},
```

define, for `q` in the quaternions,

```latex
X_N(q)=\prod_j\left(1-\frac{4\mu_j(N)^2}{\delta_N^2}\,q(1-q)\right).
```

On the usual complex slice it is the Fredholm determinant
`\det\bigl(\mathrm{Id}-4\delta_N^{-2}q(1-q)T_N^2\bigr)`. It satisfies `X_N(0)=X_N(1)=1`,
`X_N(1-q)=X_N(q)` and `X_N(\overline q)=X_N(q)`.

### 4.2 The zero classification

For each nonzero eigenvalue put `d_j=\delta_N^2/\mu_j(N)^2`. The factor equation
`q(1-q)=d_j/4` has the solutions

```latex
\begin{cases}
\Re q=\tfrac12,\quad |q|=\tfrac12\sqrt{d_j-1}, & d_j>1,\\[2mm]
q=\tfrac12\ \text{(double)}, & d_j=1,\\[2mm]
q=\tfrac12\bigl(1\pm\sqrt{1-d_j}\bigr), & 0<d_j<1 .
\end{cases}
```

The nonreal zeros therefore lie on `\Re q=1/2`, and every zero off that hyperplane is real and comes
from an eigenvalue with `|\mu_j|>\delta_N`; compactness leaves only finitely many such pairs.

### 4.3 The dictionary (the single factor is verified)

For `0<\eta<1/2`,

```latex
X_N(q)\ne0\ \text{for}\ \Re q>1-\eta
\quad\Longleftrightarrow\quad
\|T_N\|\le\frac{\delta_N}{2\sqrt{\eta(1-\eta)}} .
```

The half-space is open, so boundary zeros and equality in the norm bound are allowed. A norm bound
`\|T_N\|\le M_N` with `M_N>\delta_N` gives the zero-free width

```latex
\eta(M_N)=\frac{1-\sqrt{1-\delta_N^2/M_N^2}}{2},
\qquad
\eta(M_N)\bigl(1-\eta(M_N)\bigr)=\frac{\delta_N^2}{4M_N^2}.
```

### 4.4 What GRH alone supplies

**GRH(N).** Every nontrivial zero of every primitive Dirichlet `L`-function whose conductor divides
`N` has real part `1/2`.

**Theorem 6.2.** For sufficiently large even `N` satisfying GRH(N),

```latex
\|T_N\|\;\le\;\|T_N\|_{\mathrm{HS}}\;\ll\;(\log N)^2 .
```

The proof splits `T_N=P_N-D_N-K_N` and bounds the three components separately; the estimates do not
measure cancellation between them. The dictionary then gives a zero-free width
`\eta_N^{\mathrm{GRH}}\asymp\mathfrak S(N)/(N\log N)`, which is too narrow to make the Goldbach error
smaller than the main term.

---

## 5. The hypotheses S and R, and the state of S

### 5.1 Hypothesis S

Fix beforehand a positive function `h(N)\to\infty` such that, eventually,

```latex
\eta_N=\frac{h(N)^2(\log N)^3}{N\mathfrak S(N)}\le\frac14 .
```

For every sufficiently large even `N` satisfying GRH(N), `X_N(q)` has no zeros in `\Re q>1-\eta_N`.

By the dictionary this is equivalent to

```latex
\|T_N\|\;\le\;\frac{\mathfrak S(N)}{2h(N)\sqrt{1-\eta_N}} ,
```

and it gives `G(N)=c_\phi\mathfrak S(N)+O_\phi(\mathfrak S(N)/h(N))` (Theorem 1.1).

### 5.2 Hypothesis R

For every sufficiently large even `N` satisfying GRH(N), every zero of `X_N(q)` has real part `1/2`.
By the zero classification this is equivalent to `\|T_N\|\le\delta_N`, and it gives
`G(N)=c_\phi\mathfrak S(N)+O_\phi\bigl(\sqrt{\mathfrak S(N)/N}\,(\log N)^{3/2}\bigr)`
(Theorem 1.2). R implies S for every admissible `h`.

### 5.3 The refutation of S in the universal reading (verified)

The platform's feasibility study of 2026-12-02 records that, under global Dirichlet GRH, with the
predetermined function

```latex
h_0(N)=\frac{\sqrt N}{(\log N)^2},
```

the paper's Hardy operator has spectral zeros entering S's half-space at arbitrarily large even moduli.
The corresponding audit lemma — the width `1/(4\log N)`, coming from
`h(N)=\sqrt{N\mathfrak S(N)/(4(\log N)^4)}` — is verified on the platform, and the task that stated S
as a norm bound on two vertical lines is **refuted with a verified refutation**.

What survives is the paper's Theorem 1.1 reading: a **pre-selected** slow `h` for which `S(h)` is
proved separately. The feasibility study records `h(N)=\log\log N` as a choice still allowed by the
known norm lower bound. Do not attempt to prove S in the universal reading.

---

## 6. Hypothesis C

Hypothesis C is the platform's own candidate, not a hypothesis of the paper. The formulation below
follows the platform's task statement; the frozen formal statement is the task file
`L-goldbach-li-liu-hypothesis-c`.

### 6.1 The two fixed weights and their Riesz vectors

Put `y=8(u-\tfrac12)` and

```latex
b(u)=\exp\!\left(-\frac{1}{1-y^2}\right)\quad(|y|<1),
\qquad b(u)=0\quad\text{otherwise}.
```

Normalize `b` and `(y^2-m)b` in `L^2`, where `m` is the `b^2`-weighted mean of `y^2`. Call the
resulting weights `F_1,F_2`; they are real, symmetric and orthonormal, and supported in `[3/8,5/8]`.
Put

```latex
Df=\frac f2-uf'(u),
\qquad
U=e^2\sum_i\int\frac{|DF_i(u)|^2}{2\pi}\,du .
```

The two **Riesz vectors** `v_1,v_2` are fixed by the explicit densities

```latex
\frac{\sqrt u\,DF_i(u)}{\sqrt{2\pi}\,w_N(\tau)},
\qquad u=e^{-\tau}/N,
```

in the Fourier–Laplace model of the strip Hardy space, where
`w_N(\tau)=e^{2\alpha_N\tau}+e^{2\beta\tau}` is that model's weight. The direction may depend on
`N`.

### 6.2 The statement

> **Hypothesis C.** For every sufficiently large eligible even `N`, there is a unit real coefficient
> vector `v` in the real plane spanned by `v_1,v_2` for which
>
> ```latex
> \left\langle\left(T_N-\frac{\mathfrak S(N)}{4U}\,I\right)_{\!+}v,\ v\right\rangle
> \ \le\ \frac{\mathfrak S(N)}{4}.
> ```

Here "eligible" means: even, `N>e^{10}`, and satisfying GRH(N). The positive part is taken in the
spectral sense, over the full Hardy eigenbasis, with multiplicity counted by basis vectors.

### 6.3 The route the platform has sketched

1. **Truncation.** Fu's `primeResidual` gives an `O(\log^{-16}N)` operator error for the true `T_N`.
   Two of the three blue-team support tasks are verified: the shortened Perron cutoff and the Hardy
   energy of a shorter Perron column. The third, the truncated Gram matrix at powers of two, is open.
2. **Gram matrix.** Prove that the smallest eigenvalue of the real Gram matrix of the two truncated
   operator images is at most `\mathfrak S(N)^2/(16U)`.
3. **Spectral budget.** Use `(x-t)_+\le x^2/(4t)` with `t=\mathfrak S(N)/(4U)` to convert the Gram
   bound into the bound of §6.2.
4. **Consequence (platform-stated, not re-derived here).** If C holds, the low spectrum and the
   excess positive spectrum each consume at most a quarter of the main term, and the Li–Liu
   quadratic-form identity gives at least half the main term. With a fixed central upper envelope, the
   verified prime-power removal then gives central prime pairs for all sufficiently large even `N`.
   Global GRH discharges the local condition.

### 6.4 What is already verified on the platform

| item | content | status |
|---|---|---|
| odd-character projection | Lemma 3.1, `G=D-P` | proved |
| prime-power removal | §2.5.3 | proved |
| spectral zero-free factor | the single-factor dictionary | proved |
| hypothesis-S refutation | the audit at width `1/(4\log N)` | proved |
| spectral norm region | the stateable form of S | refuted, verified |
| blue: short Perron cutoff | `O(\log^{-16}N)` vector errors for `m\ge18\log\log N` | proved |
| blue: Perron column energy | Hardy energy of a shorter Perron column | proved |
| red team B: real low rank | positive rank at many low thresholds | proved |
| blue: dyadic Gram | truncated Gram matrix at powers of two | open |
| hypothesis C | the statement of §6.2 | open |
| nine obstruction tasks | central-positive, filtered-plane, macroscopic-mixed, miss-erh-split-pair, miss-positive-rank, miss-signed-tail, relative-sample, window-sieve, window-signed | open |

### 6.5 Known pitfalls (from the platform's audit)

* **Norm equality.** Proposition 5.3 gives `\widetilde T_N=T_N\oplus0` on
  `L^2(\Gamma_N)=H_N\oplus H_N^\perp`, so the boundary operator and its Hardy restriction have the
  same operator norm. Any statement claiming a strictly larger norm for the boundary operator is
  wrong.
* **Lemma 7.2.** For the paper's Mellin weight, `I_D=D(N)` and `I_{\mathcal K}=-c_\phi\mathfrak S(N)`,
  so `I_{\mathcal P}-I_D-I_{\mathcal K}=c_\phi\mathfrak S(N)-G(N)`. The lemma does **not** give
  `I_D+I_{\mathcal K}=0`, and it does not give cancellation of the two terms on arbitrary Hardy test
  vectors. An attack on C that uses test functions must compute the model's contribution on the chosen
  vector.
* **Quantifiers.** The frozen statement of the refuted S-task quantified over every preassigned
  admissible `h`; that is the reading that fails. A statement about a specific `h` must name it.

---

## 7. The problem

### 7.1 Positive resolution

Prove Hypothesis C as stated in §6.2, with all constants, for the frozen weights `F_1,F_2`, the frozen
constant `U` and the frozen threshold `\mathfrak S(N)/(4U)`, under GRH(N) for every sufficiently large
eligible even `N`.

### 7.2 Negative resolution

Prove that Hypothesis C is false: exhibit arbitrarily large eligible even `N` for which every unit
vector `v` in the real plane spanned by `v_1,v_2` satisfies

```latex
\left\langle\left(T_N-\frac{\mathfrak S(N)}{4U}\,I\right)_{\!+}v,\ v\right\rangle
\ >\ \frac{\mathfrak S(N)}{4}.
```

A refutation of one of the intermediate claims of §6.3 — for example a lower bound for the smallest
eigenvalue of the truncated Gram matrix along some family of moduli — is a partial result, not a
negative resolution.

### 7.3 Conditional reduction

A theorem "if `H` then Hypothesis C", with `H` explicit, checkable, strictly weaker than C, and
satisfying all of:

* **(N1)** `H` is not freely satisfiable by a choice of the frozen data (the weights, `U`, the
  threshold, the direction).
* **(N2)** `H` is not equivalent to C.
* **(N3)** `H` is strictly weaker than C, and is itself true at `N` or is proved.
* **(N4)** `H` is uniform in `N` in the sense of the problem (all sufficiently large eligible even
  `N`).
* **(N5)** the thresholds of any truncation used (the Perron cutoff, the strip endpoints) are
  controlled, and the statement says where GRH(N) enters.

### 7.4 What is not admissible

* A proof of S or R in place of C: S is refuted in the universal reading, and R is a different,
  stronger statement.
* A change of the frozen weights, of `U`, or of the threshold.
* A statement about the operator norm `\|T_N\|` in place of the directional bound of §6.2: the point
  of C is that it is directional, and the norm-level statements are exactly what S and R assert.
* A numerical screening at accessible `N` presented as a proof.

---

## 8. The deliverable

Deliver `(T)` in one of the shapes of §0, together with `(V)`, `(P)` and `(M)`.

---

## 9. The topic map (ATG.json format)

Return a JSON object with two top-level keys, `meta` and `root`, in the following format.

```json
{
  "meta": {
    "title": "Hypothesis C — topic map",
    "subtitle": "Route status for the directional spectral bound",
    "updated": "YYYY-MM-DD",
    "source": "the documents and verified modules you used",
    "statusHelp": {
      "dead": "Closed analytically, refuted, or shown insufficient for the stated encoding.",
      "pending": "Work in progress or partially established; not yet proved or disproved.",
      "verified": "Kernel-checked or source-checked result, or an explicitly identified independently audited paper result.",
      "unstarted": "Open, with no substantive work yet; untried."
    },
    "difficultyHelp": "Estimated REMAINING effort to resolve the node (rough planning heuristic, not a measurement). Closed nodes = 0. Anchors: ~0.1 routine formalization of understood math; ~0.4-0.6 moderate construction/estimate; 1.0 hard unstarted synthetic construction (the reference); ~1.2-1.5 harder analytic core / decisive gain; ~2-3 breakthrough-level or fundamental open problem. Difficulty is not additive across coupled nodes; containers reflect the whole sub-route. Off-path nodes are scored but not prioritized."
  },
  "root": {
    "id": "hypo-c",
    "label": "Hypothesis C",
    "status": "pending",
    "milestone": "...",
    "evidence": "...",
    "summary": "...",
    "tags": ["open"],
    "children": [],
    "difficulty": 1.4,
    "itemId": 1
  }
}
```

Every node carries the keys `id`, `label`, `status`, `milestone`, `evidence`, `summary`, `tags`,
`children`, `difficulty`, `itemId` (a unique integer), and optionally `offPath` (a boolean). Split the
problem into the sub-topics you actually worked on or considered — for example the truncation step, the
Gram-matrix step, the spectral-budget step, the consequence for the main term, and each obstruction you
found — and give every node a status and a difficulty on the scale above. Mark nodes that are not on
the logical path to Hypothesis C with `"offPath": true`, and `"status": "dead"` when they are closed.

---

## 10. Hygiene and acceptance

* **No hidden choice that changes the mathematics.** The weights `F_1,F_2`, the constant `U` and the
  threshold `\mathfrak S(N)/(4U)` are frozen by §6.1; the direction may depend on `N`.
* **Where GRH enters.** Every statement must say whether it uses GRH(N) (local, conductors dividing
  `N`) or global GRH, and where.
* **Uniformity in `N`** must be accounted for explicitly, including the thresholds of any truncation.
* **Statement discipline.** State exactly what is proved, with the hypotheses visible. Do not claim a
  Goldbach theorem unless the chain of §0 is complete.
* **Numerics.** Any numerical claim must be reproducible and labelled as evidence, not proof.
* **The pitfalls of §6.5** must be respected.

---

## 11. Notation and glossary

| symbol | meaning |
|---|---|
| `N` | even integer, the modulus and the additive target |
| `\phi`, `\Phi` | the fixed weight in `C_c^\infty([1/3,2/3])`, and `\Phi(u)=\sqrt u\,\phi(u)` |
| `c_\phi` | `\int_0^1\phi^2` |
| `\mathfrak S(N)`, `C_2` | the singular series and its constant |
| `G(N)`, `D(N)`, `P(N)` | the weighted correlation, the diagonal moment, the odd-character moment |
| `X_N^-` | the odd characters modulo `N` |
| `P_N(s,z)` | the character kernel |
| `D_N(w)` | the diagonal series |
| `K_N(s,z)`, `K_-(s,z)` | the Beta model and its kernel |
| `E_N(s,z)` | the arithmetic residual |
| `\alpha_N,\beta,\sigma_*,\Delta_N` | the strip parameters |
| `H_N`, `\Gamma_N` | the strip Hardy space and its boundary |
| `T_N`, `\mu_j(N)` | the residual operator and its nonzero eigenvalues |
| `v_N`, `Q_N` | the Riesz vector of the Goldbach functional, and its squared norm |
| `\delta_N` | `\sqrt{\mathfrak S(N)/N}\,(\log N)^{3/2}` |
| `X_N(q)` | the spectral function |
| `\eta_N`, `h(N)` | the zero-free width and the function of Hypothesis S |
| `F_1,F_2`, `U` | the two frozen weights of Hypothesis C, and `e^2\sum_i\int\lvert DF_i\rvert^2/(2\pi)` |
| `v_1,v_2` | the two frozen Riesz vectors |
| `(T_N-tI)_+` | the positive part of `T_N-tI` |
