# Hypothesis C route — milestone log (MC1–MC100)

**Scope.** This file logs the Hypothesis C route only: the directional spectral bound for the Li–Liu
operator stated in `../Hypo-C.md`. The ATG route's own milestones stay in `../ATG.md` under the MA
series. Milestones here are numbered **MC1 … MC100**; a number is never reused, and a correction is
a new milestone that cites the one it amends.

**Status legend.**

* **Dead:** Closed analytically, refuted, or shown insufficient for the stated encoding.
* **Pending:** Work in progress or partially established; not yet proved or disproved.
* **Verified:** Kernel-checked or source-checked result, or an explicitly identified independently
  audited paper result. A component verdict, not necessarily a solved route.
* **Unstarted:** Open, with no substantive work yet; untried.

**Verification convention.** **[V]** = statement read in the source and re-derived by hand;
**[N]** = independent numerical check; **[S]** = external source checked. Paper evidence is never
implied to be Lean-verified. No Lean formalization and no platform verification is claimed anywhere
in this file.

---

# MC1 — Independent audit of the note `Hypo-C/Hypothesis-C.tex`

**Milestone type:** independent audit, by hand, with independent numerical checks, of the external
note `Hypothesis-C.tex` / `Hypothesis-C.pdf` and its topic map `ATG.json` (both in this folder),
written against `../Hypo-C.md`. No new mathematical result, Lean formalization, platform
verification, production module, trusted import list, or catalogue change is claimed.
**Hypothesis C is not resolved.** The verdict recorded here was amended by MC2.

## 1. What the note establishes, and what was checked

The note fixes the series-defined operator, proves a finite two-sided approximation of the positive
part, reduces the long-range columns to explicit prime sums, computes the optimal guarantee from two
column moments, and observes that the requested form of a conditional reduction is logically
unsatisfiable. The following were re-derived and found correct.

| claim | content | check |
|---|---|---|
| §2 (5) | log-coordinate kernel `𝒦(r,s) = (2π/S)√(ω(x)ω(y))𝓑_N(x,y)` | [V] pairing against the evaluation vectors `x^{-z}/√(2πω(x))` returns `E_N(s,z̄)/[(1+s)(1+z̄)]/S` |
| §3 (6), (7) | Beta model bound and Mellin transform | [V] `1/√(xy)` turns `W_x` into the effective weight `√u/x`; the three lines are `B(1/2−z,s+z)`, `B(1/2−s,s+z)`, `−B(1/2−s,1/2−z)` |
| §4 (9) | `V*AV = I − G_F/S` for both frozen weights | [V] on the support `1_{N|n−m} = 1_{n=m}`, so the two cancel; `N|n+m` forces `n+m=N`; the model's sum line gives `𝔖(N)δ_ij` |
| §4 (8) | GRH bound for `L′/L` | [V] also for imprimitive characters: the omitted Euler factors contribute `Σ_{p|q} log p·p^{-1/2} ≪ √(log q)` |
| §5 | tail and mesh estimates behind (1) | [V] mesh error `L⁶√h = L^{-26}` at `h = L^{-64}`; 1-Lipschitz transfer through `(·−τ)_+` |
| §7 (13)–(15) | twisted prime sum, Mellin bound, mean square over numerators | [V] conventions: principal main term `I_z(ξ)`, circle-method main term `μ(q)I_z(ξ)/φ(q)`, `Σ_χ|τ(χ)|² = φ(q)²`; [N] checked at `q = 3, 4, 9` |
| §9 (19) | long-range columns are explicit prime sums | [V] above `X = NL⁶⁰` the diagonal is `≈ NL/x`, the model is `o(L^{-36})`, proper powers cost `O(N^{-1/4}L^{3/2}log⁴)` |
| §10 | sharp upper matrix; two-column data cannot refute C | [V] `(J*|Y|J)² ≼ J*Y²J = τ²I + H_X`; equality with `D₀ = 2τI` on `ran B_X`; `D₀ = −cI`, `c ≥ ‖H_X‖/τ`, gives `Y ≼ 0` by Schur |
| §10 (21) | necessary long-range energy | [V] Cauchy–Schwarz on `(τ²I+H_X)^{1/2}` with `w = Q^{1/2}a` |
| §10c (23) | exact finite test including equality | [V] `√h_j = L^{-32}2^{-4j}` against a multiplier cost `O(e^{2j})`, and `e²/16 = 0.46 < 1/2` |
| §11 | quantifier obstruction to the conditional reduction | [V] `C ⟹ H`, `H ⟹̸ C` and a theorem `H ⟹ C` are jointly inconsistent |
| §10b–10c (22) | two-moment semidefinite optimum | [V] scalar case `Q=I, C=0, D=I` gives `Θ = 1/2`, attained by `Y = [[0,1],[1,0]]`, `V = e₁`. The realization argument was **not** verified line by line |

**One minor gap.** §5 bounds the arithmetic kernel's Fourier transform using (8), but the transform
sits at `Re s = Re z = 0`, that is `L′/L` on the critical line, where (8) does not apply. The
standard GRH bound `|L′/L(1/2+it,χ)| ≪ log²(2q(3+|t|))` closes it.

## 2. The mislabelling found

The kernel of the note contains the diagonal term

```latex
\mathfrak B_N^{\mathrm{diag}}(x,y)
=-\frac1{xy}\sum_{n\le\min(x,y)}\Lambda(n)^2n
\;\approx\;-\frac{\min(x,y)\log\min(x,y)}{2\max(x,y)},
```

but the shift identity (10) is written for the off-diagonal lines only, and §6's claim that the
kernel vanishes for `x < M/2` is false for `𝓑_N`. [V]

* **Below the support** (`x < 3N/8`) the diagonal's contribution to `(Av_j)(r)` vanishes: the sum
  over `n ≤ x` factors out and multiplies `∫u^{-3/2}DF_j(u)\,du = 0`. [N] `6·10^{-13}` and
  `2·10^{-13}`.
* **Above the support** (`x ∈ [5N/8, 11N/8)`) there are no difference lines, so the diagonal is
  uncancelled:

  ```latex
  (Av_j)(r)\approx-\frac{2\pi}{\mathfrak S(N)\sqrt{2\pi}}\,
   \sqrt{\omega(x)}\,\frac{N}{x}\,\log N\,D_j,
  \qquad D_j=\int\sqrt u\,F_j(u)\,du\neq0 .
  ```

  [N] at `N = 10⁶`: the `y`-integral is `0.950·N log N·D_j` and `0.952·N log N·D_j`, with
  `D_1 = 0.3039`, `D_2 = 0.1012`; the `L²(dr)` contribution of the diagonal alone over
  `x ∈ [5N/8, 11N/8]` is `≈ 19.3/𝔖(N)²` and `≈ 2.1/𝔖(N)²` — a leading-order estimate, not an exact
  operator computation.

## 3. Defects found in the brief `../Hypo-C.md`

1. **The printed Euler factor.** §2 reproduces the paper's `∏_{p>2,p∤N}(1 + (p^{-w}−1)/(p−2))`,
   which is wrong; the series-defined local factor is `(1 + p^{-w}/(p−2))/(1 − p^{-w})`. [N] checked
   at `p = 3, 5, 7, 11` and `w = 1, 2, 3` (the printed factor gives `1/3` at `p = 3, w = 1` instead
   of `2`). The note's correction is right.
2. **The conditional-reduction wording.** (N2) "not equivalent to C" together with (N3) "strictly
   weaker than C" makes a theorem "if `H` then C" unsatisfiable, as the note's §11 observes. Either
   the comparison is restated as "easier to check", or (N3) is dropped.

## 4. Verdict as first recorded

(16), (17), (2), (3) are false as printed, since the diagonal contributes `≈ log²N·O(1)/𝔖(N)²` to
`‖P_XAJ‖_HS²`; the pointwise bound (11) survives, since `log M ≪ log²M`. Theorem T(ii), T(iii),
(4) and (21) were recorded here as invalid, because they rest on (2) and (3).
**This verdict was amended by MC2 and must not be quoted without it.**

## 5. Files

* `Hypothesis-C.tex` / `Hypothesis-C.pdf` — the audited note.
* `ATG.json` — the note's own topic map; its nodes `short`, `log-average`, `power-average`,
  `exceptional`, `columns/upper` and `negative/obstruction` are affected by §2.
* `../Hypo-C.md` — the brief, with the two defects of §3.
* `AUDIT.md` — the audit record, kept in step with this file.

---

# MC2 — Correction to MC1: the omitted diagonal term is negative semidefinite, so the route survives

**Milestone type:** correction to MC1, prompted by the question whether (10), (16), (17), (2), (3)
can be repaired. No new mathematical result is claimed beyond the sign computation below; no Lean
formalization and no platform verification. **Hypothesis C remains open.**

## 1. The sign of the omitted term

The diagonal part of the kernel of `A` is

```latex
\mathcal K^{\mathrm{diag}}(r,s)
=-\frac{2\pi}{S}\sum_{n}\Lambda(n)^2n\,g_n(r)g_n(s),
\qquad
g_n(r)=\sqrt{\omega(e^r)}\,e^{-r}\,\mathbf 1_{n\le e^r},
```

a **negative** sum of rank-one kernels. Hence `A_diag ≤ 0`. [N] at `N = 10⁴` on a 160-point grid:
the quadratic form of `A_diag` has largest eigenvalue `1.7·10^{-16}` and smallest `−0.82`.

With `A′ := A − A_diag` (the off-diagonal operator) one has `A ≤ A′`, and by monotonicity of
`x ↦ (x−τ)_+`

```latex
\mathcal P_N=V^*(A-\tau I)_+V\ \le\ V^*(A'-\tau I)_+V .
```

Dropping the diagonal is therefore legitimate in every upper bound, that is, in the proof direction.

## 2. The four corrections

| claim | correction |
|---|---|
| (10) | add the explicit diagonal term: `𝓑_N = (1/√(xy))Σ_{1≤k≤K}[Δ_-(kN)+Δ_-(-kN)−Δ_+(kN)] − (1/(xy))Σ_{n≤min(x,y),(n,N)=1}Λ(n)²n + O(log⁵(2M)/√(xy))` |
| (16), (17) | correct **as derived**, for the off-diagonal kernel `𝓑_N − 𝓑_N^{diag}`; for `𝓑_N` the bound gains `|𝓑_N^{diag}|²` |
| (2), (3) | hold for `A′`, with the same exceptional sets, by the note's own §8 and §8b integration |
| (4), (21), T(ii), T(iii) | unchanged: the sharp upper matrix built from the off-diagonal columns bounds `V*(A′−τI)_+V`, hence `𝒫_N`; (21) follows from (4) as before |

## 3. Amended verdict

(2) and (3) were never wrong as mathematics; they were stated for `A` when the derivation was for
`A′`. The diagonal's `≈ log²N` contribution to `‖P_XAJ‖_HS²` is real, but it sits in a negative
operator and is discarded in the direction that matters. Theorem T(ii), T(iii), (4) and (21) are
**mislabelled, not dead**.

**What must not be dropped.** In the refutation direction, and in the exact identities (9), (22)
and (23), the true operator `A` is required; the diagonal is favourable there as well, but it
cannot be discarded.

## 4. What remains open

Unchanged from MC1: the exceptional moduli of the mean-square estimates, including the powers of
two; the dyadic Gram task; any arithmetic witness for or against C; the realization argument behind
(22); and the critical-line gap in §5. **No verdict on Hypothesis C follows from this audit.**

## 5. Records amended

* `AUDIT.md` — verdict rewritten, §2.4 added, §4 repair path rewritten, heading changed from "fatal
  error" to "mislabelling".
* `../ATG.md` MA34 — reduced to a pointer to this file.
* `../ATG.json` `meta.source` — the MA34 clause shortened to a pointer.

---

# MC3 — Diagnosis: Item 17 (exceptional moduli) is Goldbach-hard

**Milestone type:** diagnosis, by hand, of the remaining obstacle of the route. No new theorem about
Hypothesis C, no Lean formalization, no platform verification. **Hypothesis C remains open**, and
nothing here proves or refutes it.

## 1. The claim

The route needs the mean-square estimates (2)/(3) for the off-diagonal operator `A′` **pointwise,
for every eligible even `N`**. Item 17 of `ATG.json` (`exceptional`) is exactly that upgrade. It is
not a technical lemma: a bound of the required strength implies the binary Goldbach conjecture.

## 2. The mechanism

On the support window of the frozen weights there are no difference lines (`|n−m| ≤ 5N/8 < N`) and
only the `k = 1` sum line. With

```latex
\Delta_j(N;x)=\sum_{m\ge N-x}\Lambda(N-m)\Lambda(m)\sqrt{N-m}\,F_j(m/N)
-\mathfrak S(N)\int_{N-x}^{N}\sqrt{N-u}\,F_j(u/N)\,du ,
```

the column of `A′` in the window is **[V]**

```latex
(A'v_j)(r)=\frac{2\pi}{\mathfrak S(N)\sqrt{2\pi}}\,
 \sqrt{\omega(x)}\,\frac{1}{x\sqrt N}\,\Delta_j(N;x),
\qquad x=e^r\in[3N/8,5N/8].
```

The `y`-integration uses the note's identity
`∫_{y≥m}(1/y)√(y/N)DF_j(y/N)dy/y = N^{-1/2}F_j(m/N)/√m`.

The note's Markov step needs `‖P_XA′J‖_HS ≤ L^{-16}/(2√2U)`, and `J = VQ^{-1/2}` with
`‖Q^{1/2}‖ ≤ √U`, so each `A′v_j` has `L²` norm at most `L^{-16}/(2√2)` over the window, which is
inside `x ≤ X`. Hence, in the `L²`-average sense over the window,

```latex
|\Delta_j(N;x)|\ \ll\ \sqrt N\,(\log N)^{-16}
```

on a subset of the window of positive measure, while the model is
`≍ 𝔖(N)N^{3/2}∫√{1−u}\,F_j(u)\,du`. One such `x` suffices. For `j = 1`, where
`F_1 > 0` on the window, this gives

```latex
\sum_{m\ge N-x}\Lambda(N-m)\Lambda(m)\sqrt{N-m}\,F_1(m/N)\ \gg\ \mathfrak S(N)N^{3/2},
```

so a prime-power pair `n + m = N` with both entries in `[3N/8,5N/8]` exists; the platform's verified
prime-power removal then gives primes. **Item 17, as the route needs it, therefore implies the
binary Goldbach conjecture.**

## 3. What this says about the route

* (2) and (3) are almost-all estimates, so the route as designed yields a density-one statement, and
  density-one Goldbach is classical (Chudakov–van der Corput–Estermann).
* The route's entire added value over that theorem is the exceptional set, that is, Item 17. Node
  `long-gain` (itemId 24) is the other half, and is comparably hard.
* A large-sieve bound over the characters modulo `N` gives a pointwise substitute, but far too weak:
  it does not use the cancellation between odd characters, which is where the prime-pair content
  lives.

## 4. What can be done instead

1. **A quantitative endpoint.** Tighten the exceptional count rather than removing it: (2) gives
   `O(M/(\log M)^D)`, and (3) gives `O_δ(M^{1−δ/2}(\log M)^{32})` under global GRH.
2. **State the partial result cleanly.** Outside the exceptional set of (2)/(3), the note's (iii)
   gives C at `N`; this is quotable as it stands.
3. **Keep `long-gain` as the other front**, with the corrected normalization of MC2.

## 5. Scope and caveats

* The window formula and the implication were re-derived by hand. The absence of difference lines on
  the window is immediate; the constants were not checked against a numerical evaluation of the full
  kernel.
* Node `exceptional` (itemId 17) keeps its status `pending`; its recorded difficulty `1.3` should be
  read as "at least Goldbach-hard" (2–3 on the scale), not as a moderate estimate.
* Not covered: node `long-gain`, and the equality test (23) beyond MC1.

## 6. Files

* `ATG.json` — the note's topic map, unchanged; this milestone records a reading of node
  `exceptional`, not an edit of the map.
* `Hypothesis-C.tex` / `Hypothesis-C.pdf` — the audited note.
* `../Hypo-C.md` — the brief.

---

# MC4 — Reformulation attempt: can the short range be handled by (9) and (22) alone?

**Milestone type:** analysis of a proposed escape from MC3, by hand. No new theorem about
Hypothesis C, no Lean formalization, no platform verification. **Hypothesis C remains open.**

## 1. The question

Can the short-range step be replaced by the exact first-moment identity (9), `V*AV = I − G_F/S`,
together with the two-moment optimum (22), so that no pointwise estimate on the support window is
needed?

## 2. Answer: no, for the proof direction

* The optimum (22) is the best possible bound obtainable from the data `(Q, C, D)`: the note's §10c
  shows `Θ = sup` over compact self-adjoint completions agreeing with the columns, and `Θ` is
  nondecreasing in `D` in the Loewner order, since `D = D_+ + D_-` with `D_± ≽ 0` only relaxes the
  constraints as `D` grows. So an upper bound for `𝒫_N` through (22) needs an upper bound for
  `D = V*Y²V`.
* With `Y = A − τI` and `C = V*YV`,

  ```latex
  D=V^*Y^2V=V^*A^2V-2\tau C-\tau^2Q ,
  ```

  so `D` is the Gram matrix of the images, `V*A²V`.
* On the window, `A` is the explicit diagonal plus the `k = 1` sum line minus the model, that is,
  the defect `Δ_j(N;x)` of MC3. Hence `‖AVa‖²` dominates a quadratic functional of `Δ_j(N;x)`, and
  **`D` small implies the defect small, which by MC3 gives prime pairs.** Any argument that bounds
  `D` from above for every eligible `N` therefore proves the binary Goldbach conjecture.
* The first moment alone cannot control the positive part: by (9) the spectral measure of `A` at
  `Va/‖Va‖` has mean `≈ 0`, while `τ = 1/(4U) ≪ 1`, so the positive tail above `τ` is unconstrained.
  Scalar witness: `A = diag(1,−1)`, `v = (1,1)/√2` has `⟨Av,v⟩ = 0` but
  `⟨(A−τI)_+v,v⟩ = (1−τ)/2`.

So (9) and (22) do not remove the window estimate. **The escape is closed.**

## 3. What the first moment does give: an estimate-free refutation criterion

Since `(A−τI)_+ = (A−τI) + (τI−A)_+` with `(τI−A)_+ ≽ 0`,

```latex
\mathcal P_N=V^*(A-\tau I)_+V\ \succeq\ C
\qquad\Longrightarrow\qquad
\lambda_{\min}(\mathcal P_N)\ \ge\ \lambda_{\min}\!\left(I-\frac{G_F}{S}-\tau Q\right).
```

Hence **if `λ_min(I − G_F/S − τQ) > 1/4`, then C fails at `N`** — no estimate is required, only the
exact identity (9). The criterion would fire only if the weighted Goldbach correlation matrix `G_F`
were below `(3/4)𝔖(N)` in every direction, which contradicts the expected `G_F ≈ 𝔖(N)I`. It is
therefore a clean statement rather than a likely route, and it is the only gain from this direction.

## 4. Difficulty re-pricing

The note's scale reserves `2–3` for a breakthrough-level or fundamental open problem, and the main
`../ATG.json` uses `3.0` for its own fundamental target and `1.8` for Goldbach-bridge sub-steps.
Item 17 is not a bridge sub-step: it is the obstacle itself. [V] by MC3 and MC4.

| node | itemId | old | new |
|---|---|---|---|
| `exceptional` | 17 | 1.3 | **2.8** |
| `short` (container) | 12 | 1.25 | **2.5** |
| `hypo-c` (root) | 1 | 1.4 | **2.5** |

Node `long-gain` (itemId 24) is left at 1.4, with a recorded suspicion rather than a diagnosis:
summing its prime sum over the residue classes modulo `N` returns the same weighted defect as leading
term, so it is probably comparably hard, but the argument there is heuristic.

These are the auditor's edits to the note's own topic map `ATG.json`; the map's other fields are
untouched.

## 5. Scope

* Not covered: the refutation route beyond the criterion of §3; the equality test (23); node
  `long-gain` beyond the suspicion of §4.
* `../ATG.md` MA34 remains a pointer to this file.

## 6. Files

* `ATG.json` — the note's topic map, with the three difficulty numbers of §4 changed.
* `Hypothesis-C.tex` / `Hypothesis-C.pdf` — the audited note, §10b–10c for (22).
* `../Hypo-C.md` — the brief.
