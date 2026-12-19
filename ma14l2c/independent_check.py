"""Independent re-check of MA14.4's chain, from the library definitions.

1. splitDot f 1 a b = C*A_r  (splitPower/splitDot recomputed from their definitions)
2. (III)  <=>  A_r = sum_q C_q eps_q
3. identity (4) and weakening (5), plus the final positivity, on random admissible data.
"""
import itertools
import random
import sympy as sp

Q = ['q1', 'q2']
P = ['p1', 'p2']
I = [('q', q) for q in Q] + [('p', p) for p in P] + [('1',)]
n = 4
al = {q: sp.Symbol('al_' + q, positive=True) for q in Q}
be = {p: sp.Symbol('be_' + p, positive=True) for p in P}
M = {(q, p): sp.Symbol('M_%s_%s' % (q, p)) for q in Q for p in P}

def aval(c):
    return al[c[1]] if c[0] == 'q' else sp.Integer(1)

def bval(c):
    return be[c[1]] if c[0] == 'p' else sp.Integer(0)

z = sp.symbols('z')

def split_dot(j, a, b, support_filter=lambda tup: True):
    """splitDot f j a b, splitPower recomputed from its definition."""
    total = 0
    for tup in itertools.product(I, repeat=n):
        kinds = [c[0] for c in tup]
        if kinds.count('q') != 1 or kinds.count('p') != 1 or kinds.count('1') != n - 2:
            continue
        if not support_filter(tup):
            continue
        q = [c for c in tup if c[0] == 'q'][0][1]
        p = [c for c in tup if c[0] == 'p'][0][1]
        poly = sp.Integer(1)
        for c in tup:
            poly *= (a(c) + z * b(c))
        total += M[(q, p)] * sp.expand(poly).coeff(z, j)
    return sp.simplify(total)

C = n * (n - 1)
A_r = sum(M[(q, p)] * al[q] * be[p] for q in Q for p in P)

readout = split_dot(1, aval, bval)
assert sp.simplify(readout - C * A_r) == 0, 'readout identity failed'
print('splitDot f 1 a b = C*A_r :', 'OK')

# (III): sum M_qp beta_p (alpha_q - eps_q) = 0  <=>  A_r = sum_q C_q eps_q
eps = {q: sp.Symbol('eps_' + q) for q in Q}
Cq = {q: sum(M[(q, p)] * be[p] for p in P) for q in Q}
III = sum(M[(q, p)] * be[p] * (al[q] - eps[q]) for q in Q for p in P)
assert sp.simplify(III - (A_r - sum(Cq[q] * eps[q] for q in Q))) == 0
print('(III)  <=>  A_r = sum_q C_q eps_q :', 'OK')

# perturbed-line coefficients J0, J1 at (a-e, b+t*e), e = (eps, eta, delta)
t = sp.symbols('t')
eta = {p: sp.Symbol('eta_' + p) for p in P}
delta = sp.Symbol('delta')
U = 1 - delta

def a_pert(c):
    if c[0] == 'q':
        return al[c[1]] - eps[c[1]]
    if c[0] == 'p':
        return sp.Integer(1) - eta[c[1]]
    return U

def b_pert(c):
    if c[0] == 'q':
        return t * eps[c[1]]
    if c[0] == 'p':
        return be[c[1]] + t * eta[c[1]]
    return t * delta

J0 = split_dot(0, a_pert, b_pert)
J1 = split_dot(1, a_pert, b_pert)
I_sum = sum(M[(q, p)] * (al[q] - eps[q]) * (1 - eta[p]) for q in Q for p in P)
III_sum = sum(M[(q, p)] * be[p] * (al[q] - eps[q]) for q in Q for p in P)
II_sum = sum(M[(q, p)] * (eps[q] * (1 - eta[p]) + (al[q] - eps[q]) * eta[p])
             for q in Q for p in P)
assert sp.simplify(J0 - C * U ** (n - 2) * I_sum) == 0
expected_J1 = (C * U ** (n - 2) * III_sum
               + C * t * U ** (n - 3) * (U * II_sum + (n - 2) * delta * I_sum))
assert sp.simplify(J1 - expected_J1) == 0
print('J0, J1 closed forms (MA14.1 §2) :', 'OK')

# h1(u) = J1(a + u e, b) must be eta-independent and equal C(1+u delta)^(n-2)(A + u B)
u = sp.symbols('u')
def a_line(c):
    if c[0] == 'q':
        return al[c[1]] + u * eps[c[1]]
    if c[0] == 'p':
        return sp.Integer(1) + u * eta[c[1]]
    return 1 + u * delta

h1 = split_dot(1, a_line, bval)
Bsum = sum(M[(q, p)] * be[p] * eps[q] for q in Q for p in P)
assert sp.simplify(h1 - C * (1 + u * delta) ** (n - 2) * (A_r + u * Bsum)) == 0
print('h1(u) = C(1+u*delta)^(n-2)(A_r + u*B), eta-independent :', 'OK')

# ---------------------------------------------------------- budget identities
nS, D, F, H, lam, logS, T, logC = sp.symbols('n D F H lambda logS T logC', real=True)
X = D + F + 4 + H
B = nS * X - lam * (logS + 2 * H - T)
rhs4 = (nS - 2 * lam) * H + nS * (D + F + 4) - lam * logS - (1 - lam) * T - logC
assert sp.expand(B - (T + logC) - rhs4) == 0
print('identity (4) :', 'OK')

# weakening (5) on random admissible data
random.seed(7)
worst = None
for _ in range(200000):
    nn = random.randint(2, 40)
    ll = random.uniform(1e-6, 1 - 1e-6)
    HH = random.uniform(0, 50)
    logN = random.uniform(1, 30)
    dd = random.uniform(0, logN)
    DD = logN - dd + random.uniform(0, 5)     # D >= logN - d
    FF = random.uniform(0, 5)                # F >= 0
    kk = random.uniform(0, 2 * logN)         # kappa_N >= 0
    logS_v = logN + kk - random.uniform(0, 5)  # logS <= logN + kappa
    cc = random.uniform(0, 10)               # |log eps| >= 0
    TT = logN + cc - random.uniform(0, 30)   # T <= logN + |log eps|
    logC_v = random.uniform(-5, nn)          # log C <= n
    lhs = (nn - 1) * logN - nn * dd + 3 * nn - kk - cc
    rhs = ((nn - 2 * ll) * HH + nn * (DD + FF + 4) - ll * logS_v
           - (1 - ll) * TT - logC_v)
    assert lhs <= rhs + 1e-9, (nn, ll, lhs, rhs)
    gap = rhs - lhs
    if worst is None or gap < worst:
        worst = gap
print('weakening (5) on 2e5 random admissible samples : OK (min gap %.3g)' % worst)

# final positivity: min over n>=2 of the RHS of (5)
for logN in (10, 20, 40):
    dd = sp.log(logN) + 1.0
    kk = 2 * sp.log(1 + logN)
    c = 2.0
    val = 2 * (logN - dd + 3) - logN - kk - c
    print('log N = %d : value of (5) RHS at n=2 = %.3f' % (logN, float(val)))
