# Independent audit of the Hypothesis C note

**Audited:** `Hypo-C/Hypothesis-C.tex` / `Hypo-C/Hypothesis-C.pdf` (522 lines, dated 30 December 2026)
and its topic map `Hypo-C/ATG.json`, against the brief `Hypo-C.md`.
**Date of audit:** 31 December 2026. **Recorded as:** MA34 in `ATG.md`.
**Method:** re-derivation by hand of every numbered identity and estimate, plus independent
numerical checks at `N = 10^6`. No Lean formalization, no platform verification, and no claim about
the separate platform files is made here.

**Verdict.** The note's construction is sound and contains usable results. Its central mean-square
theorem is **mislabelled**: the diagonal term of the operator kernel is dropped from the shift
identity (10), so (16), (17), (2) and (3) are false as printed. Because the omitted term is
**negative semidefinite** (§2.4), the note's own downstream bounds — Theorem T(ii), T(iii), (4) and
(21) — survive with the off-diagonal operator `A′` in place of `A`. The route is therefore not dead;
what remains open is what the note itself lists.

---

## 1. Claims checked and found sound

| claim | content | check |
|---|---|---|
| §2 (5) | log-coordinate kernel `𝒦(r,s) = (2π/S)√(ω(x)ω(y))𝓑_N(x,y)` | pairing against the evaluation vectors `x^{-z}/√(2πω(x))` returns `E_N(s,z̄)/[(1+s)(1+z̄)]/S` exactly |
| §3 (6), (7) | Beta model bound and its Mellin transform | `1/√(xy)` turns `W_x` into the effective weight `√u/x`, giving `d^{-s-z}K_-(s,z)/[(1+s)(1+z)]`; the three lines are `B(1/2−z,s+z)`, `B(1/2−s,s+z)`, `−B(1/2−s,1/2−z)` |
| §4 (9) | `V*AV = I − G_F/S` for both frozen weights | on the support `|n−m| < N`, so `1_{N|n−m} = 1_{n=m}` and the two cancel; `N|n+m` forces `n+m=N`; the model's sum line gives `𝔖(N)δ_ij` because `F_i` is supported in `[3/8,5/8]` |
| §4 (8) | GRH bound for `L′/L` | valid also for imprimitive characters: the omitted Euler factors contribute `Σ_{p|q} log p·p^{-1/2} ≪ √(log q) ≪ log(2q)` |
| §5 | tail and mesh estimates, hence (1) | mesh error `L⁶√h = L^{-26}` at `h = L^{-64}`; the 1-Lipschitz transfer through `(·−τ)_+` is correct |
| §7 (13), (14), (15) | twisted prime sum, Mellin bound, mean square over numerators | conventions correct: principal main term `I_z(ξ)` (residue 1 of `−L′/L`, not `φ(q)/q`), circle-method main term `μ(q)I_z(ξ)/φ(q)`, and `Σ_χ|τ(χ)|² = φ(q)²` (checked at `q = 3, 4, 9`) |
| §9 (19) | long-range columns are explicit prime sums | above `X = NL⁶⁰` the diagonal is `≈ NL/x`, the model is `o(L^{-36})`, proper powers in the short variable cost `O(N^{-1/4}L^{3/2}log⁴)` by odd-character Parseval plus (13) at zero twist |
| §10 | sharp upper matrix, and "Gram data alone cannot decide" | `(J*|Y|J)² ≼ J*Y²J = τ²I + H_X`; equality with `D₀ = 2τI` on `ran B_X`, and `D₀ = −cI`, `c ≥ ‖H_X‖/τ`, gives `Y ≼ 0` by Schur |
| §10 (21) | necessary long-range energy | Cauchy–Schwarz on `S = (τ²I+H_X)^{1/2}` with `w = Q^{1/2}a` gives `‖b_Xa‖² > τ(1−4L^{-16}) + (1/2−2L^{-16})²/q_a` |
| §10b–10c (22) | two-moment optimum | right object; scalar check `Q=I, C=0, D=I` gives `Θ = 1/2`, attained by `Y = [[0,1],[1,0]]`, `V = e₁`. The full realization argument in §10b–10c was **not** verified line by line |
| §10c (23) | exact finite test including equality | exponent bookkeeping correct: `√h_j = L^{-32}2^{-4j}` against a multiplier cost `O(e^{2j})`, and `e²/16 = 0.46 < 1/2` |
| §11 | logical obstruction to the conditional reduction | valid: `C ⟹ H`, `H ⟹̸ C` and a theorem `H ⟹ C` are jointly inconsistent, and (23) makes C equivalent to the family of finite inequalities |

**One minor gap.** §5 bounds the arithmetic kernel's Fourier transform using (8), but the transform
sits at `Re s = Re z = 0`, that is `L′/L` on the critical line, where (8) (which needs `η > 0`) does
not apply. The standard GRH bound `|L′/L(1/2+it,χ)| ≪ log²(2q(3+|t|))` closes it.

---

## 2. The mislabelling: the diagonal is missing from (10)

### 2.1 What is wrong

The kernel of §2 contains the diagonal term

```latex
\mathfrak B_N^{\mathrm{diag}}(x,y)
=-\frac1{xy}\sum_{n\le\min(x,y)}\Lambda(n)^2n
\;\approx\;-\frac{\min(x,y)\log\min(x,y)}{2\max(x,y)} .
```

The shift identity (10) is written for the off-diagonal lines only, and §6's opening claim "the
kernel vanishes for `x < M/2`" is false for `𝓑_N`.

### 2.2 Why it is not harmless

Applying the operator to a frozen direction `v_j` and evaluating the output at `x`:

* **Below the support** (`x < 3N/8`) the diagonal's contribution vanishes. The sum over `n ≤ x` is
  independent of `y`, so it factors out and multiplies

  ```latex
  \int u^{-3/2}DF_j(u)\,du=0 ,
  ```

  confirmed numerically to `6·10^{-13}` (`j=1`) and `2·10^{-13}` (`j=2`).

* **Above the support** (`x ∈ [5N/8, 11N/8)`) there are no difference lines at all, so the diagonal
  is uncancelled, and the sum over `n ≤ y` no longer factors:

  ```latex
  (Av_j)(r)\;\approx\;
  -\frac{2\pi}{\mathfrak S(N)\sqrt{2\pi}}\,
   \sqrt{\omega(x)}\,\frac{N}{x}\,\log N\,D_j ,
  \qquad D_j=\int\sqrt u\,F_j(u)\,du\neq0 .
  ```

  Numerically, the `y`-integral is `I_j = 0.950·N log N·D_j` (`j=1`) and `0.952·N log N·D_j`
  (`j=2`), with `D_1 = 0.3039`, `D_2 = 0.1012`.

* The `L²(dr)` contribution of the diagonal alone over `x ∈ [5N/8, 11N/8]`, with `𝔖(N) = 1` and
  `N = 10⁶` (`log N = 13.82`), is `≈ 19.3` for `j=1` and `≈ 2.1` for `j=2`. This is a leading-order
  estimate, not an exact operator computation, but it is a lower bound in size, not an artefact.

### 2.3 What fails

| claim | status |
|---|---|
| (10) | identity for the off-diagonal kernel only |
| (11) | survives: `log M ≪ log²M` |
| (16), (17) | as printed, false for `𝓑_N`; **correct as derived**, for the off-diagonal kernel `𝓑_N − 𝓑_N^{diag}` |
| (2), (3) | as printed, false for `A`; **correct with `A` replaced by the off-diagonal operator `A′`** (§2.4) |
| Theorem T(ii), T(iii), (4), (21) | mislabelled, not dead: they survive with `A′` in place of `A` (§2.4) |

### 2.4 The omitted term is negative semidefinite, so the route survives

The diagonal part of the kernel of `A` is

```latex
\mathcal K^{\mathrm{diag}}(r,s)
=-\frac{2\pi}{S}\sum_{n}\Lambda(n)^2n\,g_n(r)g_n(s),
\qquad
g_n(r)=\sqrt{\omega(e^r)}\,e^{-r}\,\mathbf 1_{n\le e^r},
```

a **negative** sum of rank-one kernels. Hence the diagonal operator `A_diag` is negative semidefinite,
and with `A′ := A − A_diag` (the off-diagonal operator) one has `A ≤ A′`, so by monotonicity of
`x ↦ (x−τ)_+`

```latex
\mathcal P_N=V^*(A-\tau I)_+V\ \le\ V^*(A'-\tau I)_+V .
```

Dropping the diagonal is therefore legitimate in every upper bound — that is, in the proof direction.
Checked numerically at `N = 10⁴` on a 160-point grid: the quadratic form of `A_diag` has largest
eigenvalue `1.7·10^{-16}` and smallest `−0.82`.

The corrected statements are then:

* **(10)** add the diagonal term, which is explicit:
  `𝓑_N = (1/√(xy))Σ_{1≤k≤K}[Δ_-(kN)+Δ_-(-kN)−Δ_+(kN)] − (1/(xy))Σ_{n≤min(x,y),(n,N)=1}Λ(n)²n + O(log⁵(2M)/√(xy))`.
* **(16), (17)** hold for `𝓑_N − 𝓑_N^{diag}`, which is what the note's derivation actually proves;
  for `𝓑_N` the bound is `|𝓑_N|² ≪ |𝓑_N^{diag}|² + (the printed bound)`.
* **(2), (3)** hold for `A′`, with the same exceptional sets, by the note's own §8 and §8b
  integration.
* **(4), (21)** are unchanged: the sharp upper matrix built from the off-diagonal columns bounds
  `V*(A′−τI)_+V`, hence `𝒫_N`, and (21) follows from (4) as before.

**What must not be dropped.** In the refutation direction, and in the exact identities (9), (22) and
(23), the true operator `A` is required; the diagonal is a favourable term there as well, but it
cannot be discarded.

---

## 3. Defects found in the brief `Hypo-C.md`

1. **The printed Euler factor.** `Hypo-C.md` §2 reproduces the paper's
   `𝒫_N(w) = ∏_{p>2,p∤N}(1 + (p^{-w}−1)/(p−2))`, which is wrong. The series-defined local factor is
   `(1 + p^{-w}/(p−2))/(1 − p^{-w})`; checked at `p = 3, 5, 7, 11` and `w = 1, 2, 3` (the printed
   factor gives `1/3` at `p = 3, w = 1` instead of `2`). The note's correction is right, and its
   `𝒫_N(w) = ∏_{p>2,p∤N}(1 + p^{-w}/(p−2))` is correct.
2. **The conditional-reduction wording.** (N2) "not equivalent to C" together with (N3) "strictly
   weaker than C" makes a theorem "if `H` then C" unsatisfiable, as the note's §11 observes. Either
   the comparison must be restated as "easier to check", or (N3) must be dropped.

---

## 4. Repair path

The repair is a relabelling plus one monotonicity step; see §2.4.

* Write `A = A′ + A_diag` with `A_diag ≤ 0`, so `A ≤ A′` and `(A−τI)_+ ≤ (A′−τI)_+`.
* (16) and (17) apply to `A′` as the note derived them, so the short-range columns of `A′` are quiet
  in mean square, with the note's exceptional set.
* (2), (3), (4) and (21) then hold for `A′`, and (4) bounds `𝒫_N` itself.
* The exact identities (9), (22) and (23) keep the true operator. The first moment is explicit,
  `C = V*YV = I − G_F/S − τQ`, and the second moment `D = V*Y²V` splits into an explicit diagonal
  part and a mean-square-small off-diagonal part.

So the surviving route is the note's own: quiet off-diagonal columns in mean square, the explicit
diagonal dropped from the upper bounds, the sharp upper matrix (4), and, for the exact finite test,
(23). The exceptional-modulus problem of (2)/(3), including the powers of two, is unchanged.

---

## 5. Scope

* **Not covered here.** The audit of `Item-173-adaptive-certificates.md` (Item 173, round four), which
  is recorded separately as MA33.
* **Not verified line by line.** The realization argument behind (22) in §10b–10c.
* **Open.** The exceptional moduli of the mean-square estimates, including the powers of two; no
  arithmetic witness for or against C; the dyadic Gram task.
* **Status of C.** Unchanged: open. Nothing here proves or refutes it.

---

## 6. Later milestones

The milestone log `ATG.md` in this folder continues the audit:

* **MC3** — diagnosis: the pointwise short-range bound the route needs (Item 17 of `ATG.json`)
  implies the binary Goldbach conjecture, so it is not a technical lemma.
* **MC4** — reformulation attempt: (9) and (22) do not remove that estimate, because the two-moment
  optimum needs the second moment, whose window part is the weighted Goldbach defect. The first
  moment does give an estimate-free refutation criterion. Difficulty numbers re-priced:
  `exceptional` 1.3 → 2.8, `short` 1.25 → 2.5, root 1.4 → 2.5.
