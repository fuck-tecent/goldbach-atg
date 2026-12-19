# ATG question — row-sum nonvanishing for the Goldbach incidence matrix

**Node:** `ma14-l2-rowsum-nonvanishing` · MA14.1 §7 · MA14.2 §7
**Recorded statement:** `m_q = Σ_p M_qp ≢ 0` — "the one genuinely open arithmetic input" for the
direct (non-assembler) fixed-`N` budget no-go of MA14.1 §3–§4, as repaired in MA14.2 §4.

**How to read this file.** It is self-contained: no repository, code, or external reference is
available beyond what is written here. Every number quoted below was recomputed with two
independent implementations that agree; §7 explains the algorithm and §8 gives a hand-checkable
certificate for the smallest counterexample.

---

## 0. Bottom line

1. The input the argument actually needs is **weaker** than the recorded one. It needs only
   `A₀ ≠ 0`, i.e. **not all** row sums vanish (§2).
2. The recorded strong form ("**every** row sum is nonzero") is **false**. The smallest
   counterexample is `N = 3128`, where the rows `q = 29, 31, 71, 101, 103` all have row sum `0`
   (§8). About 12% of all rows vanish for `N ≤ 400000`. The earlier numerical claim "no row sum
   vanishes for any even `N ≤ 50000`" was produced with a faulty Möbius sieve (§5, "Correction of
   the record") and should be discarded.
3. The weak form (`∃ q` with `m_q ≠ 0`) holds for **every** even `N ≤ 400000` with nonempty
   support, in both weight conventions (§5). It is open in general.
4. There is a clean sufficient condition (§4, Lemma): with `m*` the smallest `m > U` that
   contributes, any prime `q` in a short window near `N/(2m*)` for which `N − m*·q` is prime gives
   a row with `m_q = a_m* ≠ 0`. Proving that such a `q` exists for every large even `N` is a
   Goldbach-type problem with a multiplier `m* ≍ N^{1/5}` and prescribed intervals.

---

## 1. The object

Fix an even integer `N ≥ 4` and write

```latex
U=\left\lfloor N^{1/5}\right\rfloor,\qquad X=\frac N2,\qquad
a_m=\sum_{d\mid m,\ d>U}\mu(d).
```

Here `U^5 ≤ N < (U+1)^5`, `μ` is the Möbius function, and `a_m` is the truncated Möbius tail
(`truncatedMoebius U m` in the Lean port). A *prime power* is `p^β` with `p` prime and `β ≥ 1`.

For primes `q` and `p` define the integer matrix

```latex
M_{qp}=\sum_{\nu\ge 1}\sum_{\beta\ge 1}\sum_{m>U}
  a_m\,
  \mathbf 1\!\left\{
    q^{\nu}>U,\;
    m\,q^{\nu}<\frac N2,\;
    \frac N2<p^{\beta}<N,\;
    m\,q^{\nu}+p^{\beta}=N,\;
    (p,N)=1
  \right\}.
```

Equivalently, `M_qp` is the signed count of representations `N = m·q^ν + p^β` with `m > U`,
`q^ν > U`, `N/2 < p^β < N`, `(p,N) = 1`; the sign of a representation is `a_m`.

* `Q = { q prime : M_qp ≠ 0 for some p }` (support rows), `P = { p prime : M_qp ≠ 0 for some q }`.
  The framework's index set is `I = Q ⊕ P ⊕ {1}`; rows outside the support have `m_q = 0`
  trivially, so the statement must be read as a statement about the support rows.
* **Row sums:** `m_q = Σ_p M_qp`.
* For an integer `r ≥ 2` put `α_q = q^{1/r} − 1`, `β_p = p^{1/r} − 1`, and

```latex
A_r=\sum_{q,p}M_{qp}\,\alpha_q\beta_p,
\qquad
A_0=\sum_q m_q\,\alpha_q=\sum_{q,p}M_{qp}\,\alpha_q .
```

**Provenance of the formula (fixes the sign convention).** Let `χ` run over the `φ(N)` Dirichlet
characters mod `N`, `K = diag(χ(−1))`, `x_q(χ) = Σ_{ν≥1, q^ν>U} Σ_{m>U, m q^ν < N/2} a_m χ(m q^ν)`,
`y_p(χ) = Σ_{β≥1, N/2 < p^β < N} χ(p^β)`. Then `M_qp = φ(N)^{-1} x_qᵀ K y_p` by character
orthogonality. **There is no `χ`-dependent sign in `M_qp`**: every sign comes from `a_m`.

**Bridge identity (sanity check for implementations).**

```latex
\sum_{q,p}M_{qp}\,(\log q)(\log p)
  =\sum_{k<N/2,\;(N-k,N)=1} c_k\,\Lambda(N-k),
\qquad
c_k=\sum_{mn=k,\;m,n>U} a_m\,\Lambda(n).
```

---

## 2. Why the input is needed, and exactly how much of it

The surrounding model (MA14.1 §2) is the ordered pair-supported root-degree candidate in Branch 2:
index set `I = Q ⊕ P ⊕ {1}`, atoms `a(q) = α_q`, `a(p) = a(1) = 1`, `b(q) = b(1) = 0`,
`b(p) = β_p`, weight `M_qp` on each of the `n(n−1)` ordered tuples carrying one `q`, one `p` and
`n−2` unit coordinates, perturbation `e(q) = ε_q`, `e(p) = η_p`, `e(1) = δ ≠ 1`. Vanishing of the
perturbed line to order `R = 1` is equivalent to

```latex
\text{(I)}\quad \sum_{q,p}M_{qp}(\alpha_q-\varepsilon_q)(1-\eta_p)=0,
\qquad
\text{(II)}\quad \sum_{q,p}M_{qp}\bigl[\varepsilon_q(1-\eta_p)+(\alpha_q-\varepsilon_q)\eta_p\bigr]=0,
\qquad
\text{(III)}\quad \sum_{q,p}M_{qp}\beta_p(\alpha_q-\varepsilon_q)=0 .
```

Adding (I) and (II) gives the bilinear identity

```latex
A_0=\sum_q m_q\,\alpha_q=\sum_{q,p}M_{qp}\,\varepsilon_q\eta_p .
```

If `A₀ ≠ 0`, then `η ≠ 0` and, in the all-conjugate (house) reading,
`house(e)² ≥ house(A₀)/S_M` with `S_M = Σ|M_qp| ≤ (N/2)(1+log N)²`, while averaging over the
conjugates `q^{1/r} ↦ ζ_r^{k} q^{1/r}` gives
`house(A₀)² ≥ Σ_q m_q² q^{2/r} + (Σ_q m_q)²`. A single nonzero row sum therefore already yields
`house(e) ≳ N^{-1/2}(log N)^{-1}`, which is what the fixed-`N` budget argument consumes
(MA14.1 §3–§4; the `Δ < 1/2` repair is MA14.2 §4). Here `house(x) = max_σ |σ(x)|`.

Because `{q^{1/r} : q ∈ Q} ∪ {1}` is linearly independent over `ℚ` for `r ≥ 2` and distinct
primes,

```latex
A_0=0\quad\Longleftrightarrow\quad m_q=0\ \text{for every }q\in Q .
```

**Consequently the input actually required is the weak form: `∃ q ∈ Q` with `m_q ≠ 0`.** The
recorded strong form (`m_q ≠ 0` for every `q ∈ Q`) is stronger than needed — and, as §5 shows,
false.

---

## 3. Elementary facts about the weights

* **F1.** For `m > 1`, `a_m = −Σ_{d | m, d ≤ U} μ(d)`. Hence `a_m = μ(m)` for `U < m ≤ 2U` (every
  proper divisor of `m` is `≤ m/2 ≤ U`). Empirically `a_m ∈ {−1, 0, 1}` for `N ≤ 10^4`,
  `{−1, 0, 1, 2}` for `N ≤ 10^5`, and `{−1, 0, 1, 2, 3}` at `N = 10^6`.
* **F2.** Only `m` coprime to `N` contribute. If `g = gcd(m,N) > 1` and `N − m q^ν = p^β`, then
  `p | g | N`, so the term is excluded by `(p,N) = 1`. In particular (for even `N`) all
  contributing `m` are odd.
* **F3.** `m_q = Σ_{m ∈ R_q} a_m`, where `R_q` is the **multiset** of `m > U`, `(m,N) = 1`, for
  which there exist `ν ≥ 1`, `β ≥ 1` and a prime `p` with `q^ν > U`, `m q^ν + p^β = N`,
  `N/2 < p^β < N`, `(p,N) = 1`. A given `m` can occur several times (different `ν` or `β`), so
  cancellation is possible and does occur.
* **F4.** `a_m < 0` whenever `m` has no prime factor `≤ U` (then `a_m = −1`); `a_m = 0` whenever
  `m = p·k` with `p ≤ U < k` and `k` free of prime factors `≤ U`; mixed small-factor patterns
  give `a_m > 0`.

---

## 4. A clean sufficient condition

**Lemma (top window).** Let

```latex
m^*=\min\bigl\{\,m>U:\ a_m\neq 0\ \text{and}\ \gcd(m,N)=1\,\bigr\}.
```

Let `q` be a prime with `q > U` and

```latex
\frac{N}{2(m^*+1)}<q<\frac{N}{2m^*},
\qquad
q^2\ge \frac{N}{2(U+1)},
```

and suppose `N − m*·q` is prime. Then row `q` has exactly one contribution and

```latex
m_q=a_{m^*}\neq 0 .
```

*Proof.* A contribution to row `q` needs `m q^ν < N/2`. The condition `q² ≥ N/(2(U+1))` excludes
`ν ≥ 2` (which would need `q^ν < N/(2(U+1))` since `m > U`). For `ν = 1`, `q > N/(2(m*+1))` forces
`m < N/(2q) < m*+1`, hence `m ≤ m*`. Every `m < m*` with `a_m ≠ 0` has `gcd(m,N) > 1` and so does
not contribute by F2. The value `m = m*` contributes `a_m*` exactly once (`N − m* q` is prime).
∎

Since `m*` is odd and `m* = U + O(1)` empirically (`m* − U ≤ 12` for all even `N ≤ 400000`;
`m* − U = 1` in 45% of cases and `≤ 4` in 96%), the window has length `≈ N/(2 m*²) ≍ N^{3/5}`, the
row index is `q ≍ N^{4/5}/2`, and the reflected prime lies in

```latex
p=N-m^*q\ \in\ \Bigl(\frac N2,\ \frac N2+\frac{N}{2(m^*+1)}\Bigr),
\qquad p\equiv N \pmod{m^*}.
```

So the weak form follows from the two-linear-forms statement

> **(S)** For every sufficiently large even `N`, with `m*` as above, there is a prime `q` in
> `(N/(2(m*+1)), N/(2m*))` such that `N − m*·q` is prime.

Equivalently: `N = m*·q + p` with `q, p` prime, `q ∈ (N/(2(m*+1)), N/(2m*))`, and
`p ∈ (N/2, N/2 + N/(2(m*+1)))`. This is a binary Goldbach problem with a prescribed multiplier
`m* ≍ N^{1/5}` and both primes restricted to intervals of length `≍ N^{3/5}` and `≍ N^{4/5}`.

**Data for (S).** It holds for every even `N` with `170182 < N ≤ 400000`. Below that there are
1176 failures (largest failing `N = 170182`); the mean number of admissible `q` in the window
grows from `3.5` (`N < 50000`) to `20.3` (`350000 ≤ N ≤ 400000`).

---

## 5. What is known numerically (recomputed, corrected)

All figures below use a correct Möbius function and the standard weight
`a_m = Σ_{d|m, d>U} μ(d)`; two independent implementations (a direct loop and a vectorised
scan) agree exactly.

**Standard convention, all even `N` with `4 ≤ N ≤ 400000`:**

| quantity | value |
|---|---|
| support rows (total over all `N`) | 133 840 587 |
| rows with `m_q = 0` | 16 510 389 (12.34%) |
| rows with exactly one contribution | 47 922 500 (35.81%) |
| rows whose contributions all have `a_m < 0` | 55 901 996 (41.8%) |
| rows whose contributions all have `a_m > 0` | 18 614 295 (13.9%) |
| rows with contributions of both signs | 59 324 296 (44.3%) |
| first even `N` with a zero row | `3128` |
| even `N` (nonempty support) with **all** rows zero | **none** |
| even `N` with empty support (`Q = ∅`) | `4, 6, 8, 10, 12, 14, 16, 18, 24, 30, 36, 42, 48, 60, 90, 210` |
| even `N` (nonempty support) with no all-negative row | none |
| even `N` (nonempty support) with no single-term row | `56, 108, 156, 228, 280, 770` |
| even `N` (nonempty support) with no row having an odd number of odd-weight contributions | `56, 108, 280, 770` |
| even `N` (nonempty support) with `Σ_q m_q = 0` | 37 values, first `161846` |
| share of rows with `m_q > 0` (`N ≤ 100000`) | 13.6% |

Zero-row share by range: 7.4% for `N < 20000`, then 11.5%, 11.4%, 11.3%, 11.2% in the buckets
`[20000,40000)`, `[40000,60000)`, `[60000,80000)`, `[80000,100000)`.

**Alternative convention `a_m = μ(m)` (used in the MA5.3 numerics), all even `N ≤ 400000`:**
first zero row at `N = 244`; 13.14% of rows vanish; no even `N` has all rows zero; the same 16
values of `N` have empty support.

**Correction of the record.** The claim in MA14.1 §6–§7 that "no row sum vanishes for any tested
even `N ≤ 50000`" came from a script whose Möbius sieve marked as composite only multiples of
prime squares, so squarefree composites (`6, 10, 15, 21, …`) were treated as primes. With a
correct `μ` the row sums change and zero rows appear from `N = 3128` on. The identities checked
in MA14.3 (`J₀ = J₁ = 0` identically in `t`, `J₂ = C·U^{n−2}·t·(A_r + t·A₀)`) hold for every
matrix `M`, so they are unaffected; the numerical values of `A_r`, `A₀` and `S_M` quoted there
are not.

---

## 6. The questions

**Q1 — the input actually needed.** Prove or disprove:

> For every even `N ≥ N₀` (an absolute constant), there exists a prime `q` with `m_q ≠ 0`.
> Equivalently, `A₀ ≠ 0` for every large even `N`.

An unconditional proof, a proof under an explicitly named standard hypothesis (GRH,
Elliott–Halberstam, …), or a counterexample are all acceptable; please state the constant `N₀`
or the exact hypothesis.

**Q2 — is (S) within reach?** With `m* ≍ N^{1/5}` as in §4: is the existence of a prime
`q ∈ (N/(2(m*+1)), N/(2m*))` with `N − m*·q` prime provable for every large even `N`? Please
assess, with the relevant sifting/level parameters made explicit:

* the lower-bound (linear/beta) sieve for the two linear forms `t ↦ q₀ + t` and
  `t ↦ p₀ − m*·t` over an interval of length `≈ N/(2m*²) ≍ N^{3/5}`, where one needs to sieve up
  to `z ≈ N^{1/2}` (so `s = log D / log z ≈ 6/5`, far below the dimension-2 sifting limit
  `β₂ ≈ 4.27`);
* the circle method with a *growing* modulus `m* ≍ N^{1/5}` for the reflected prime
  `p ≡ N (mod m*)`, including what is available from zero-density estimates, the PNT in
  arithmetic progressions to moduli of this size, and possible exceptional zeros;
* a weighted sieve or a Harman-type argument;
* what is the best theorem currently available of the shape "for every large even `N` there are
  primes `p ∈ I₁`, `q ∈ I₂` with `N = m·q + p`", and for which interval lengths / exponents.

If (S) is out of reach unconditionally, say precisely which hypothesis would suffice.

**Q3 — routes that avoid a prime-pair lower bound.** Is there a structural argument forcing a
nonzero row sum without proving the existence of a prime pair? Please evaluate, and either
develop or rule out, at least the following candidates:

* **(a) same-sign rows.** A row whose contributions all satisfy `a_m < 0` has `m_q < 0`. Such a
  row exists for every tested `N` (41.8% of all rows are of this type). Is there a proof of
  existence?
* **(b) parity.** If a row has an odd number of contributions and all of them have odd `a_m`,
  then `m_q` is odd. Such a row exists for every tested `N` except `56, 108, 280, 770`. The total
  number of contributions is odd for about half of all `N`, and `Σ_q m_q` is odd for about half
  of all `N`, so the plain "total parity" argument is insufficient.
* **(c) a weight.** Is there an explicit weight `w` for which `Σ_q w(q) m_q` is provably nonzero
  for every large even `N`? (The unweighted total vanishes at 37 values of `N ≤ 400000`.)
* **(d) the divisor structure.** `m_q = −Σ_{d ≤ U} μ(d)·#{m' : U < d m' < N/(2q^ν), N − d m' q^ν a
  prime power}` — a truncated Möbius sum over primes in progressions of modulus `d·q^ν`. Can
  nonvanishing be obtained from error terms in the PNT in arithmetic progressions?

**Q4 — what should replace the recorded strong form?** Given that about 12% of all rows vanish:
is there a natural correct statement? For example: (a) a quantitative lower bound for the number
of nonvanishing rows (numerically about 88% of the support rows); (b) a natural subfamily that
never vanishes (single-term rows fail only at `56, 108, 156, 228, 280, 770`); (c) a structural
characterisation of vanishing rows — in the smallest example every cancellation is between a
prime `m` (`a_m = −1`) and a product of two small primes such as `15 = 3·5` (`a_15 = +1`).

**Q5 — robustness.** How do the answers to Q1–Q4 change with the alternative weight `a_m = μ(m)`,
with a different cutoff (say `U = ⌊N^{1/3}⌋`), or with `X ≠ N/2` in the reflected interval?

**Q6 — adjacent, optional.** If Q1 is settled, the remaining gap for the *per-place* reading
(MA14.2 §3) is different: one needs a quantitative lower bound for `|σ(A₀)|` at the single
embedding `σ` used by the local estimate, where `σ(α_q) = ζ_r^{k_q} q^{1/r} − 1`. Row-sum
nonvanishing gives `A₀ ≠ 0` but no bound at a prescribed place. Any nontrivial bound (or an
obstruction) would be valuable; this is not the question asked above.

---

## 7. How the data were produced (reproducible in a few lines)

For each even `N`:

1. `U = ⌊N^{1/5}⌋`; build `a_m` for `U < m ≤ N/2` from `a_m = −Σ_{d | m, d ≤ U} μ(d)`.
2. Build the set `PP` of prime powers `k` with `N/2 < k < N` whose base prime does not divide `N`.
3. For every prime power `n = q^ν > U` and every `m` with `U < m < N/(2n)`, if `N − m·n ∈ PP`
   then `a_m` is added to `M_{q,p}` (`p` = base of `N − m·n`) and to the row sum `m_q`.
4. Rows are the primes `q` with at least one nonzero entry; the row sum is the sum of all
   contributions in that row.

Two independent implementations (one enumerating `m` then `n`, one enumerating `n` then `m` with
vectorised lookups) give identical matrices and row sums at every `N` compared, including the
counterexample below.

---

## 8. Certificate for the smallest counterexample (`N = 3128`)

`N = 3128`, `U = ⌊3128^{1/5}⌋ = 5` (`5^5 = 3125 ≤ 3128 < 6^5`). For `U = 5` the only squarefree
divisors `≤ U` are `1, 2, 3, 5`, so `a_m = −1 + [2|m] + [3|m] + [5|m]`. Take the row `q = 71`.
Since `71² = 5041 > N/2`, only `ν = 1` is possible, and the admissible range of `m` is
`5 < m < 3128/142 = 22.03`, i.e. `m ∈ {6, …, 22}`. The values with `a_m ≠ 0` and the
corresponding complements are:

| `m` | `a_m` | `N − 71m` | factorisation |
|---|---|---|---|
| 6 | `+1` | 2702 | `2·7·193` |
| 7 | `−1` | 2631 | `3·877` |
| 10 | `+1` | 2418 | `2·3·13·31` |
| 11 | `−1` | 2347 | prime |
| 12 | `+1` | 2276 | `2²·569` |
| 13 | `−1` | 2205 | `3²·5·7²` |
| 15 | `+1` | 2063 | prime |
| 17 | `−1` | 1921 | `17·113` |
| 18 | `+1` | 1850 | `2·5²·37` |
| 19 | `−1` | 1779 | `3·593` |
| 20 | `+1` | 1708 | `2²·7·61` |

(`m = 8, 9, 14, 16, 21, 22` have `a_m = 0` and are irrelevant.) Only `m = 11` and `m = 15` give
an admissible prime power, namely `3128 = 11·71 + 2347` and `3128 = 15·71 + 2063`, with
`2347, 2063 ∤ 3128 = 2³·17·23`. Hence

```latex
m_{71}=a_{11}+a_{15}=-1+1=0.
```

The other vanishing rows at `N = 3128` are

* `q = 29`: `11·29 + 53²`, `15·29 + 2693`, `29·29 + 2287`, `45·29 + 1823`, with `a = −1, +1, −1, +1`
* `q = 31`: `15·31 + 2663`, `19·31 + 2539`, `45·31 + 1733`, `49·31 + 1609`, with `a = +1, −1, +1, −1`
* `q = 101`: `11·101 + 2017`, `15·101 + 1613`, with `a = −1, +1`
* `q = 103`: `13·103 + 1789`, `15·103 + 1583`, with `a = −1, +1`

For every even `N < 3128` no row sum vanishes.

---

## 9. What a satisfactory answer looks like

* A proof of Q1 (unconditional, or conditional with the hypothesis stated exactly), with the
  range of validity made explicit; or a counterexample.
* If (S) is the route, a precise statement of the analytic input it needs (sieve level, modulus
  range, interval lengths) and whether that input is known.
* A corrected replacement for the strong form (Q4), ideally one that is both true and provable.
* A statement that could be formalised in Lean 4 / Mathlib is a welcome bonus but not required.
