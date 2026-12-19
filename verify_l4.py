"""Independent symbolic check for MA14 §5 (L4): full line vanishing + degree/rate
eligibility in the ordered pair-supported f=M root-degree model, Branch 2.

Model (MA4-MA7 / MA14 L1, MA14.1 §2):
  I = Q + P + {1}
  a(q)=alpha_q = q^(1/r)-1,  a(p)=1, a(1)=1
  b(q)=0,                    b(p)=beta_p = p^(1/r)-1, b(1)=0
  f = M_qp on each of the n(n-1) ordered tuples with one q, one p, n-2 units
  e(q)=eps_q, e(p)=eta_p, e(1)=delta != 1,  U = 1-delta != 0

Definitions taken from the library (Dual/SplitPower.lean):
  splitPower n j a b i = coeff_j( prod_k (a(i_k) + X*b(i_k)) )
  splitDot   f j a b   = sum_i f(i) * splitPower n j a b i
  PairVanishes f theta a b  <=>  for all j with j <= theta*n, splitDot f j a b = 0

Checked here (all from the definitions, no closed forms assumed):
  1. J_j(t) := splitDot f j (a-e) (b+t*e) for j=0,1,2 against the MA14.1 §2 formulas
     (brute force over ordered tuples, several n).
  2. The degenerate Branch-2 perturbation  eps_q = alpha_q,  eta_p = 1,  delta free:
        J_0(t) = 0 and J_1(t) = 0 identically in t (symbolic M, alpha, beta, delta),
        i.e. PairVanishes f theta' (a-e) (b+t*e) for every t whenever 1 <= theta'*n < 2.
  3. R >= 2 is impossible for that perturbation when A_r != 0 (J_2 != 0),
     and the MA3 Lemma-2 divisibility test passes: (1+u)^2 | h_0, (1+u) | h_1.
  4. The structural mechanism: if (a-e) vanishes on two coordinates of every supported
     tuple then J_j = 0 for j <= 1 and every t, for ANY direction b+t*e.
"""
import itertools
import sympy as sp

z, t, u = sp.symbols('z t u')
X = sp.Symbol('X')

Q = [2, 3, 5]
P = [7, 11, 13]
alpha = {q: sp.Symbol(f'alpha_{q}') for q in Q}
beta = {p: sp.Symbol(f'beta_{p}') for p in P}
eps = {q: sp.Symbol(f'eps_{q}') for q in Q}
eta = {p: sp.Symbol(f'eta_{p}') for p in P}
delta = sp.Symbol('delta')
U = 1 - delta
# fully symbolic incidence matrix (no arithmetic input at all)
Msym = {(q, p): sp.Symbol(f'M_{q}_{p}') for q in Q for p in P}

I = [('q', q) for q in Q] + [('p', p) for p in P] + [('1', None)]


def a_val(idx):
    kind, v = idx
    return alpha[v] if kind == 'q' else sp.Integer(1)


def b_val(idx):
    kind, v = idx
    return beta[v] if kind == 'p' else sp.Integer(0)


def e_val(idx):
    kind, v = idx
    if kind == 'q':
        return eps[v]
    if kind == 'p':
        return eta[v]
    return delta


def support_tuples(M, n):
    out = []
    for q in Q:
        for p in P:
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    tup = [('1', None)] * n
                    tup[i] = ('q', q)
                    tup[j] = ('p', p)
                    out.append((tup, M[(q, p)]))
    return out


def splitPower(tup, j, av, bv):
    poly = sp.Integer(1)
    for idx in tup:
        poly = poly * (av(idx) + X * bv(idx))
    poly = sp.Poly(sp.expand(poly), X)
    return poly.coeff_monomial(X ** j)


def splitDot(tups, j, av, bv):
    return sp.expand(sum(w * splitPower(tup, j, av, bv) for tup, w in tups))


def a_minus_e(idx):
    return a_val(idx) - e_val(idx)


def b_plus_te(idx):
    return b_val(idx) + t * e_val(idx)


def a_plus_ue(idx):
    return a_val(idx) + u * e_val(idx)


print("=" * 78)
print("1. J_0, J_1, J_2 against the MA14.1 §2 closed forms (brute force, symbolic M)")
print("=" * 78)
for n in [2, 3, 4, 5, 6, 7]:
    tups = support_tuples(Msym, n)
    C = n * (n - 1)
    A = sum(Msym[(q, p)] * alpha[q] * beta[p] for q in Q for p in P)
    I_c = sum(Msym[(q, p)] * (alpha[q] - eps[q]) * (1 - eta[p]) for q in Q for p in P)
    II_c = sum(Msym[(q, p)] * (eps[q] * (1 - eta[p]) + (alpha[q] - eps[q]) * eta[p])
               for q in Q for p in P)
    III_c = sum(Msym[(q, p)] * beta[p] * (alpha[q] - eps[q]) for q in Q for p in P)
    J0 = splitDot(tups, 0, a_minus_e, b_plus_te)
    J1 = splitDot(tups, 1, a_minus_e, b_plus_te)
    J0_claim = C * U ** (n - 2) * I_c
    J1_claim = C * U ** (n - 2) * III_c + C * t * U ** (n - 3) * (U * II_c + (n - 2) * delta * I_c)
    ok0 = sp.expand(J0 - J0_claim) == 0
    ok1 = sp.expand(J1 - J1_claim) == 0
    print(f"  n={n}: #tuples={len(tups)}  J0 formula ok: {ok0}   J1 formula ok: {ok1}")

print()
print("=" * 78)
print("2. Degenerate Branch-2 perturbation: eps_q = alpha_q, eta_p = 1, delta free")
print("=" * 78)
deg = {eps[q]: alpha[q] for q in Q}
deg.update({eta[p]: sp.Integer(1) for p in P})
for n in [2, 3, 4, 5, 6, 7]:
    tups = support_tuples(Msym, n)
    C = n * (n - 1)
    J0 = sp.expand(splitDot(tups, 0, a_minus_e, b_plus_te).subs(deg))
    J1 = sp.expand(splitDot(tups, 1, a_minus_e, b_plus_te).subs(deg))
    J2 = sp.expand(splitDot(tups, 2, a_minus_e, b_plus_te).subs(deg))
    A = sum(Msym[(q, p)] * alpha[q] * beta[p] for q in Q for p in P)
    A0 = sum(Msym[(q, p)] * alpha[q] for q in Q for p in P)
    J2_claim = C * U ** (n - 2) * t * (A + t * A0)
    print(f"  n={n}: J0={J0}  J1={J1}   J2 == C*U^(n-2)*t*(A + t*A0): "
          f"{sp.expand(J2 - J2_claim) == 0}")
    # MA3 Lemma 2 divisibility test for the same e
    h0 = sp.expand(splitDot(tups, 0, a_plus_ue, b_val).subs(deg))
    h1 = sp.expand(splitDot(tups, 1, a_plus_ue, b_val).subs(deg))
    h0_claim = C * A0 * (1 + u * delta) ** (n - 2) * (1 + u) ** 2
    h1_claim = C * A * (1 + u * delta) ** (n - 2) * (1 + u)
    d0 = sp.diff(h0, u)
    print(f"        h0 == C*A0*(1+u*delta)^(n-2)*(1+u)^2: {sp.expand(h0 - h0_claim) == 0};"
          f"  h1 == C*A*(1+u*delta)^(n-2)*(1+u): {sp.expand(h1 - h1_claim) == 0}")
    print(f"        h0(-1)={sp.expand(h0.subs(u, -1))}, h0'(-1)={sp.expand(d0.subs(u, -1))}, "
          f"h1(-1)={sp.expand(h1.subs(u, -1))}   [Lemma 2 at R=1 needs all three = 0]")

print()
print("=" * 78)
print("3. Structural mechanism: two zero coordinates of (a-e) kill J_0 and J_1")
print("=" * 78)
# generic direction atoms B (no structure at all), two vanishing coordinates
B1, B2, B3 = sp.symbols('B1 B2 B3')
for n in [2, 3, 5, 6]:
    prod = sp.Integer(1)
    # positions 0,1 carry a-e = 0; the rest carry generic A-values
    As = [sp.Integer(0), sp.Integer(0)] + [sp.Symbol(f'A{k}') for k in range(2, n)]
    Bs = [B1, B2] + [sp.Symbol(f'B{k}') for k in range(2, n)]
    for A_, B_ in zip(As, Bs):
        prod = prod * (A_ + X * B_)
    poly = sp.Poly(sp.expand(prod), X)
    print(f"  n={n}: coeffs of X^0, X^1 in prod_k ((a-e)(i_k) + X*B(i_k)) = "
          f"{[poly.coeff_monomial(X ** j) for j in (0, 1)]}")

print()
print("=" * 78)
print("4. General-n closed forms for J_0, J_1, J_2 (symbolic n, via the tuple factorization)")
print("=" * 78)
n = sp.Symbol('n', integer=True, positive=True)
W0 = U ** (n - 2)
W1 = (n - 2) * U ** (n - 3) * t * delta
W2 = sp.binomial(n - 2, 2) * U ** (n - 4) * t ** 2 * delta ** 2
q_fac = (alpha[2] - eps[2]) + X * t * eps[2]            # Q coordinate
p_fac = (1 - eta[7]) + X * (beta[7] + t * eta[7])       # P coordinate
unit_fac = W0 + X * W1 + X ** 2 * W2                   # (U + X t delta)^(n-2), through X^2
prod = sp.Poly(sp.expand(q_fac * p_fac * unit_fac), X)
C = n * (n - 1)
M11 = Msym[(2, 7)]
print("  per-tuple J0 coefficient :", sp.factor(prod.coeff_monomial(X ** 0)))
print("  per-tuple J1 coefficient :", sp.factor(prod.coeff_monomial(X ** 1)))
print("  per-tuple J2 coefficient :", sp.factor(prod.coeff_monomial(X ** 2)))
j1 = sp.expand(prod.coeff_monomial(X ** 1))
j1_claim = (U ** (n - 2) * (alpha[2] - eps[2]) * beta[7]
            + t * U ** (n - 3) * (U * (eps[2] * (1 - eta[7]) + (alpha[2] - eps[2]) * eta[7])
                                  + (n - 2) * delta * (alpha[2] - eps[2]) * (1 - eta[7])))
print("  per-tuple J1 matches MA14.1 §2 form:", sp.expand(j1 - j1_claim) == 0)
# With a symbolic exponent n, sympy does not combine (1-delta)^(n-3)*(1-delta) with
# (1-delta)^(n-2), so the line above can print False for a true identity.  The check that
# actually matters divides out the common (1-delta)^(n-3) first (gen_n_check.py repeats it
# for concrete n):
print("  per-tuple J1 matches MA14.1 §2 form (factored):",
      sp.simplify(j1 / U ** (n - 3) - j1_claim / U ** (n - 3)) == 0)
j2 = sp.expand(prod.coeff_monomial(X ** 2))
print("  degenerate specialization of per-tuple J2:",
      sp.factor(j2.subs({eps[2]: alpha[2], eta[7]: 1})))
