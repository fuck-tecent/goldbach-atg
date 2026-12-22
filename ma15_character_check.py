"""Symbolic check for the character-model full perturbation-family vanishing (ATG node
`rank-one-hvan`, milestone MA2 §6 · ATG.block §2).

Model (MA1 §5 / MA8 §1 / MA9 §1 / MA10):

    I      = Chars + {u}
    a(chi) = A_chi,          a(u) = 1
    b(chi) = B_chi,          b(u) = 0
    e(chi) = eps_chi,        e(u) = delta
    c      = a - e           (the cheap base atom of the family)
    f      = sigma(chi) on the C(n,2) tuples with exactly two positions equal to chi and
             units elsewhere, plus a free coefficient `w` on the constant tuple (u,...,u).

Definitions taken from the library (Dual/SplitPower.lean):

    splitPower n j a b i = coeff_j( prod_k (a(i_k) + X*b(i_k)) )
    splitDot   f j a b   = sum_i f(i) * splitPower n j a b i
    PairVanishes f th a b  <=>  for all j with j <= th*n, splitDot f j a b = 0

Everything below is recomputed from those definitions by brute force over ALL tuples
i : Fin n -> I (no closed form is assumed), and compared with the claimed closed forms.

Checks
  1. bridge:        splitDot f 1 a b = n(n-1) * sum_chi sigma(chi) A_chi B_chi
  2. family form:   sum_j J_j(t) z^j = L^(n-2) * kappa * sum_chi sigma(chi) X_chi^2 + w L^n
                    with L = (1-delta) + z*t*delta, X_chi = (A_chi-eps_chi) + z(B_chi+t*eps_chi),
                    kappa = n(n-1)/2
  3. R = 1:         J_0 = J_1 = 0 for all t  <=>  the three displayed conditions;
                    under them the readout is n(n-1) * sum_chi sigma(chi) eps_chi B_chi
  4. R >= 2:        J_0 = J_1 = J_2 = 0 for all t  =>  readout = 0   (delta != 1)
  5. padding:       delta = 1  =>  order >= n-2 automatically, and |e| >= 1
  6. rigidity:      the bridge identity for ALL data forces the FORM
                    splitDot f 0 x 0 = kappa (x u)^(n-2) sum_chi sigma(chi) (x chi)^2 + w (x u)^n
  7. plane lemma:   for an arbitrary probe, "J_j(t) = 0 for all t, j <= R" is equivalent to
                    "the bivariate form F(c + z b + s e) has no term of total degree <= R"
  8. a concrete R = 1 instance with delta != 1 (so hvan is not vacuous in that branch)
"""
import itertools
import random
import sys

import sympy as sp

X = sp.Symbol('X')
z, s, t = sp.symbols('z s t')

CHARS = ['c0', 'c1']
SIGMA = {c: sp.Symbol(f'sig_{c}') for c in CHARS}
A = {c: sp.Symbol(f'A_{c}') for c in CHARS}
B = {c: sp.Symbol(f'B_{c}') for c in CHARS}
EPS = {c: sp.Symbol(f'eps_{c}') for c in CHARS}
DELTA = sp.Symbol('delta')
W = sp.Symbol('w')
U = 'u'

I = CHARS + [U]


def all_tuples(n):
    return list(itertools.product(I, repeat=n))


def a_val(idx):
    return A[idx] if idx != U else sp.Integer(1)


def b_val(idx):
    return B[idx] if idx != U else sp.Integer(0)


def e_val(idx):
    return EPS[idx] if idx != U else DELTA


def splitPower(tup, j, av, bv):
    poly = sp.Integer(1)
    for idx in tup:
        poly = poly * (av(idx) + X * bv(idx))
    poly = sp.Poly(sp.expand(poly), X)
    return poly.coeff_monomial(X ** j)


def splitDot(f, n, j, av, bv):
    return sp.expand(sum(f(tup) * splitPower(tup, j, av, bv) for tup in all_tuples(n)))


def a_minus_e(idx):
    return a_val(idx) - e_val(idx)


def b_plus_te(idx):
    return b_val(idx) + t * e_val(idx)


def is_sign_pair(tup, chi):
    """exactly two positions equal to chi, the rest equal to u"""
    return sum(1 for x in tup if x == chi) == 2 and all(x in (chi, U) for x in tup)


def char_probe(tup):
    """the MA1 §5 / MA10 prescribed probe, plus a free coefficient on the constant tuple"""
    val = sp.Integer(0)
    for chi in CHARS:
        if is_sign_pair(tup, chi):
            val += SIGMA[chi]
    if all(x == U for x in tup):
        val += W
    return val


def kappa_of(n):
    return sp.Rational(n * (n - 1), 2)


print("=" * 78)
print("1./2. bridge and family closed form (brute force over all tuples)")
print("=" * 78)
for n in [2, 3, 4, 5]:
    kappa = kappa_of(n)
    bridge = splitDot(char_probe, n, 1, a_val, b_val)
    bridge_claim = n * (n - 1) * sum(SIGMA[c] * A[c] * B[c] for c in CHARS)
    L = (1 - DELTA) + z * t * DELTA
    Xc = {c: (A[c] - EPS[c]) + z * (B[c] + t * EPS[c]) for c in CHARS}
    family = sp.expand(L ** (n - 2) * kappa * sum(SIGMA[c] * Xc[c] ** 2 for c in CHARS)
                       + W * L ** n)
    brute = sp.Integer(0)
    for j in range(n + 1):
        Jj = splitDot(char_probe, n, j, a_minus_e, b_plus_te)
        brute += sp.expand(Jj) * z ** j
    ok_bridge = sp.expand(bridge - bridge_claim) == 0
    ok_family = sp.expand(brute - family) == 0
    print(f"  n={n}: bridge ok: {ok_bridge}    family closed form ok: {ok_family}")
    sys.stdout.flush()

print()
print("=" * 78)
print("3. R = 1: the three conditions, and the readout identity")
print("=" * 78)
for n in [2, 3, 4, 5]:
    kappa = kappa_of(n)
    L = (1 - DELTA) + z * t * DELTA
    Xc = {c: (A[c] - EPS[c]) + z * (B[c] + t * EPS[c]) for c in CHARS}
    family = sp.expand(L ** (n - 2) * kappa * sum(SIGMA[c] * Xc[c] ** 2 for c in CHARS)
                       + W * L ** n)
    poly = sp.Poly(family, z)
    c0 = sp.expand(poly.coeff_monomial(z ** 0))
    c1 = sp.expand(poly.coeff_monomial(z ** 1))
    p0 = sp.Poly(c0, t)
    p1 = sp.Poly(c1, t)
    # raw coefficients of the family polynomial in z, split into powers of t
    raw_const = sp.expand(p0.coeff_monomial(t ** 0))
    raw_z = sp.expand(p1.coeff_monomial(t ** 0))
    raw_s = sp.expand(p1.coeff_monomial(t ** 1))
    claim_const = (1 - DELTA) ** (n - 2) * (
        kappa * sum(SIGMA[c] * (A[c] - EPS[c]) ** 2 for c in CHARS)
        + W * (1 - DELTA) ** 2)
    claim_z = (1 - DELTA) ** (n - 2) * 2 * kappa * sum(
        SIGMA[c] * (A[c] - EPS[c]) * B[c] for c in CHARS)
    # (iii'): the t-coefficient of [z^1]P, divided by the unit (1-delta)^(n-3) for n >= 3;
    # for n = 2 the exponent n-3 = -1 and (iii') reduces to (iii) directly.
    claim_s = (1 - DELTA) ** (n - 3) * (
        2 * kappa * (1 - DELTA) * sum(SIGMA[c] * (A[c] - EPS[c]) * EPS[c] for c in CHARS)
        + (n - 2) * DELTA * kappa * sum(SIGMA[c] * (A[c] - EPS[c]) ** 2 for c in CHARS)
        + n * W * (1 - DELTA) ** 2 * DELTA)
    ok_raw = (sp.simplify(raw_const - claim_const) == 0
              and sp.simplify(raw_z - claim_z) == 0
              and sp.simplify(raw_s - claim_s) == 0)
    # (i): kappa sum sigma c^2 + w (1-delta)^2 = 0  is the constant condition divided by the
    # unit (1-delta)^(n-2); (ii) is the z-condition divided by the same unit;
    # (iii) is (iii') after using (i).
    i_expr = kappa * sum(SIGMA[c] * (A[c] - EPS[c]) ** 2 for c in CHARS) + W * (1 - DELTA) ** 2
    ii_expr = 2 * kappa * sum(SIGMA[c] * (A[c] - EPS[c]) * B[c] for c in CHARS)
    iiiprime_expr = (2 * kappa * (1 - DELTA)
                     * sum(SIGMA[c] * (A[c] - EPS[c]) * EPS[c] for c in CHARS)
                     + (n - 2) * DELTA * kappa
                     * sum(SIGMA[c] * (A[c] - EPS[c]) ** 2 for c in CHARS)
                     + n * W * (1 - DELTA) ** 2 * DELTA)
    iii_expr = (2 * kappa * sum(SIGMA[c] * (A[c] - EPS[c]) * EPS[c] for c in CHARS)
                + 2 * W * (1 - DELTA) * DELTA)
    ok_i = sp.simplify(raw_const / (1 - DELTA) ** (n - 2) - i_expr) == 0
    ok_ii = sp.simplify(raw_z / (1 - DELTA) ** (n - 2) - ii_expr) == 0
    ok_iiiprime = sp.simplify(raw_s / (1 - DELTA) ** (n - 3) - iiiprime_expr) == 0
    ok_iii = sp.simplify(
        (iiiprime_expr - (1 - DELTA) * iii_expr).subs(
            sum(SIGMA[c] * (A[c] - EPS[c]) ** 2 for c in CHARS),
            -W * (1 - DELTA) ** 2 / kappa)) == 0
    readout = n * (n - 1) * sum(SIGMA[c] * A[c] * B[c] for c in CHARS)
    lin = n * (n - 1) * sum(SIGMA[c] * EPS[c] * B[c] for c in CHARS)
    ok_lin = sp.expand(ii_expr / (2 * kappa) - (readout - lin) / (n * (n - 1))) == 0
    print(f"  n={n}: raw coefficients match: {ok_raw}   (i): {ok_i}   (ii): {ok_ii}   "
          f"(iii'): {ok_iiiprime}   (iii')+(i) => (iii): {ok_iii}   "
          f"(ii) <=> readout = n(n-1) sum sigma eps B: {ok_lin}")
    sys.stdout.flush()

print()
print("=" * 78)
print("4. R >= 2 with delta != 1: the bivariate bracket is quadratic")
print("=" * 78)
for n in [2, 3, 4, 5]:
    kappa = kappa_of(n)
    Lb = (1 - DELTA) + s * DELTA                       # bivariate, in (z, s)
    Xb = {c: (A[c] - EPS[c]) + z * B[c] + s * EPS[c] for c in CHARS}
    bracket = sp.expand(kappa * sum(SIGMA[c] * Xb[c] ** 2 for c in CHARS) + W * Lb ** 2)
    pb = sp.Poly(bracket, z, s)
    deg_ok = max(sum(mon) for mon in pb.monoms()) <= 2
    cz2 = sp.expand(pb.coeff_monomial(z ** 2))
    czs = sp.expand(pb.coeff_monomial(z * s))
    cz = sp.expand(pb.coeff_monomial(z))
    cs = sp.expand(pb.coeff_monomial(s))
    c1 = sp.expand(pb.coeff_monomial(1))
    readout = n * (n - 1) * sum(SIGMA[c] * A[c] * B[c] for c in CHARS)
    # readout = n(n-1) * sum sigma (c + eps) B = (n(n-1)/(2 kappa)) * ([z]Q + [zs]Q)
    ok_readout = sp.expand(readout - (n * (n - 1) / (2 * kappa)) * (cz + czs)) == 0
    # the family polynomial is Q(z, z t) times the unit L^(n-2)
    Lf = (1 - DELTA) + z * t * DELTA
    Xf = {c: (A[c] - EPS[c]) + z * (B[c] + t * EPS[c]) for c in CHARS}
    family = sp.expand(Lf ** (n - 2) * kappa * sum(SIGMA[c] * Xf[c] ** 2 for c in CHARS)
                       + W * Lf ** n)
    ok_sub = sp.expand(family - (Lf ** (n - 2) * bracket.subs(s, z * t))) == 0
    print(f"  n={n}: bracket has total degree <= 2 in (z,s): {deg_ok}   "
          f"family = L^(n-2) * Q(z, z t): {ok_sub}")
    print(f"        [z^2]Q = kappa sum sigma B^2: "
          f"{sp.expand(cz2 - kappa * sum(SIGMA[c] * B[c] ** 2 for c in CHARS)) == 0}   "
          f"[zs]Q = 2 kappa sum sigma B eps: "
          f"{sp.expand(czs - 2 * kappa * sum(SIGMA[c] * B[c] * EPS[c] for c in CHARS)) == 0}")
    print(f"        readout = (n(n-1)/(2 kappa)) * ([z]Q + [zs]Q): {ok_readout}   "
          f"(so Q == 0 kills the readout)")
    sys.stdout.flush()

print()
print("=" * 78)
print("5. padding branch delta = 1: order >= n-2, |e| >= 1")
print("=" * 78)
for n in [2, 3, 4, 5, 6]:
    kappa = kappa_of(n)
    L = (1 - DELTA) + z * t * DELTA
    Xc = {c: (A[c] - EPS[c]) + z * (B[c] + t * EPS[c]) for c in CHARS}
    family = sp.expand(L ** (n - 2) * kappa * sum(SIGMA[c] * Xc[c] ** 2 for c in CHARS)
                       + W * L ** n)
    fam1 = sp.expand(family.subs(DELTA, 1))
    poly = sp.Poly(fam1, z)
    low = [sp.expand(poly.coeff_monomial(z ** j)) for j in range(n - 2)]
    print(f"  n={n}: coefficients of z^0..z^(n-3) vanish identically: "
          f"{all(v == 0 for v in low)}")
    sys.stdout.flush()

print()
print("=" * 78)
print("6. rigidity: the bridge for ALL data forces the form")
print("=" * 78)


def bridge_poly(f, n):
    """splitDot f 1 a b as a polynomial in the data (A_chi, B_chi)"""
    return splitDot(f, n, 1, a_val, b_val)


for n in [2, 3, 4]:
    tups = all_tuples(n)

    def keyof(tup):
        return tuple(sorted(tup, key=lambda x: (x == U, x)))

    groups = {}
    for tup in tups:
        groups.setdefault(keyof(tup), []).append(tup)
    keys = sorted(groups.keys())
    data_syms = [A[c] for c in CHARS] + [B[c] for c in CHARS]
    rows = {}
    target = n * (n - 1) * sum(SIGMA[c] * A[c] * B[c] for c in CHARS)
    target_poly = sp.Poly(sp.expand(target), *data_syms)
    for key in keys:
        rep = groups[key][0]
        f_ind = (lambda tup, rep=rep: sp.Integer(1) if tup == rep else sp.Integer(0))
        P = sp.Poly(sp.expand(bridge_poly(f_ind, n)), *data_syms)
        for mon in P.monoms():
            rows.setdefault(mon, {})[key] = P.coeff_monomial(mon)
    monoms = sorted(set(list(rows.keys()) + list(target_poly.monoms())))
    M = sp.Matrix([[rows.get(mon, {}).get(key, 0) for key in keys] for mon in monoms])
    rhs = sp.Matrix([target_poly.coeff_monomial(mon) if mon in target_poly.monoms() else 0
                     for mon in monoms])
    # class coefficient of the prescribed probe: C(n,2) tuples per character class
    pres = {}
    for key in keys:
        val = sp.Integer(0)
        for chi in CHARS:
            if sum(1 for x in key if x == chi) == 2 and all(x in (chi, U) for x in key):
                val += SIGMA[chi] * sp.binomial(n, 2)
        pres[key] = val
    pres_vec = sp.Matrix([pres[key] for key in keys])
    resid = sp.simplify(M * pres_vec - rhs)
    const_vec = sp.Matrix([sp.Integer(1) if all(x == U for x in key) else sp.Integer(0)
                           for key in keys])
    print(f"  n={n}: #classes = {len(keys)}, rank = {M.rank()}, "
          f"kernel dim = {len(keys) - M.rank()}")
    print(f"        prescribed probe solves the system: "
          f"{all(sp.simplify(v) == 0 for v in resid)}")
    print(f"        constant tuple is in the kernel: "
          f"{all(sp.simplify(v) == 0 for v in (M * const_vec))}")
    print(f"        kernel dimension (rigidity of the FORM needs exactly 1): "
          f"{len(keys) - M.rank()}")
    sys.stdout.flush()

print()
print("=" * 78)
print("7. plane lemma for an arbitrary probe (both polarities)")
print("=" * 78)
random.seed(7)
for n in [3, 4]:
    tups = all_tuples(n)
    f_rand = {tup: sp.Integer(random.randint(-3, 3)) for tup in tups}
    f = lambda tup: f_rand[tup]
    biv = sp.Integer(0)
    for tup in tups:
        term = sp.Integer(1)
        for idx in tup:
            term = term * (a_minus_e(idx) + z * b_val(idx) + s * e_val(idx))
        biv += f(tup) * term
    biv = sp.expand(biv)
    pb = sp.Poly(biv, z, s)
    for R in [0, 1, 2]:
        low_zero = all(pb.coeff_monomial(z ** j * s ** m) == 0
                       for j in range(n + 1) for m in range(n + 1) if j + m <= R)
        J = [sp.expand(splitDot(f, n, j, a_minus_e, b_plus_te)) for j in range(R + 1)]
        fam_zero = all(sp.expand(Jj) == 0 for Jj in J)
        print(f"  n={n}, R={R}: bivariate form has no term of total degree <= R: {low_zero}"
              f"   |   J_j(t) == 0 for all t, j <= R: {fam_zero}   "
              f"(must agree: {low_zero == fam_zero})")
    sys.stdout.flush()

# a positive instance of the plane lemma: a probe supported on tuples that all carry the
# coordinate c1 twice, with the perturbation moving c1 onto the atom (MA14.3 style)
print()
print("  positive instance (degenerate base atom):")
for n in [3, 4, 5]:
    tups = all_tuples(n)

    def f_deg(tup):
        return sp.Integer(1) if sum(1 for x in tup if x == 'c1') == 2 and \
            all(x in ('c1', U) for x in tup) else sp.Integer(0)

    subs = {EPS['c0']: sp.Integer(0), EPS['c1']: A['c1'] - sp.Integer(0), DELTA: sp.Integer(0)}
    biv = sp.Integer(0)
    for tup in tups:
        term = sp.Integer(1)
        for idx in tup:
            term = term * (a_minus_e(idx) + z * b_val(idx) + s * e_val(idx))
        biv += f_deg(tup) * term
    biv = sp.expand(biv.subs(subs))
    pb = sp.Poly(biv, z, s)
    for R in [0, 1]:
        low_zero = all(pb.coeff_monomial(z ** j * s ** m) == 0
                       for j in range(n + 1) for m in range(n + 1) if j + m <= R)
        J = [sp.expand(splitDot(f_deg, n, j, a_minus_e, b_plus_te).subs(subs))
             for j in range(R + 1)]
        fam_zero = all(sp.expand(Jj) == 0 for Jj in J)
        print(f"    n={n}, R={R}: bivariate: {low_zero}   family: {fam_zero}   "
              f"agree: {low_zero == fam_zero}")
    sys.stdout.flush()

print()
print("=" * 78)
print("8. a concrete R = 1 instance with delta != 1")
print("=" * 78)
# data: two characters, sigma = +1, -1
n = 5
kappa = kappa_of(n)
subs = {SIGMA['c0']: sp.Integer(1), SIGMA['c1']: sp.Integer(-1),
        A['c0']: sp.Integer(3), A['c1']: sp.Integer(5),
        B['c0']: sp.Integer(2), B['c1']: sp.Integer(7),
        DELTA: sp.Rational(1, 2), W: sp.Integer(0)}
# solve (i) and (iii) for eps_c0, eps_c1 with eps_c1 = 0 to exhibit a solution
i_eq = kappa * (subs[SIGMA['c0']] * (A['c0'] - EPS['c0']) ** 2
                + subs[SIGMA['c1']] * (A['c1'] - EPS['c1']) ** 2) \
    + W * (1 - DELTA) ** 2
iii_eq = 2 * kappa * (subs[SIGMA['c0']] * (A['c0'] - EPS['c0']) * EPS['c0']
                      + subs[SIGMA['c1']] * (A['c1'] - EPS['c1']) * EPS['c1']) \
    + 2 * W * (1 - DELTA) * DELTA
sol = sp.solve([i_eq.subs(subs), iii_eq.subs(subs)], [EPS['c0'], EPS['c1']], dict=True)
print("  solutions of (i)+(iii) for (eps_c0, eps_c1):", sol)
for sdict in sol:
    full = dict(subs)
    full.update(sdict)
    full = {k: (v.subs(full) if hasattr(v, 'subs') else v) for k, v in full.items()}
    J0 = splitDot(char_probe, n, 0, a_minus_e, b_plus_te).subs(full)
    J1 = splitDot(char_probe, n, 1, a_minus_e, b_plus_te).subs(full)
    J2 = splitDot(char_probe, n, 2, a_minus_e, b_plus_te).subs(full)
    readout = splitDot(char_probe, n, 1, a_val, b_val).subs(full)
    lin = (n * (n - 1) * (subs[SIGMA['c0']] * EPS['c0'] * B['c0']
                         + subs[SIGMA['c1']] * EPS['c1'] * B['c1'])).subs(full)
    print(f"    eps = ({full[EPS['c0']]}, {full[EPS['c1']]}): "
          f"J0 = {sp.simplify(J0)}, J1 = {sp.simplify(J1)}, J2 = {sp.simplify(J2)}")
    print(f"      readout = {sp.simplify(readout)}   n(n-1) sum sigma eps B = "
          f"{sp.simplify(lin)}   equal: {sp.simplify(readout - lin) == 0}")
    sys.stdout.flush()
