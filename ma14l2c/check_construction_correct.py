"""Exact certificates and high-precision checks for the O(r^-1/2) construction."""
import itertools
import math
import os
import sys

import mpmath as mp
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from incidence_correct import incidence, moebius_upto

N = 200
mu = moebius_upto(N)
assert all(mu[k] == sp.mobius(k) for k in range(1, N + 1))
_, Md, _, _ = incidence(N)
Q = sorted({q for q, p in Md})
P = sorted({p for q, p in Md})
M = [[Md.get((q, p), 0) for p in P] for q in Q]
nQ, nP = len(Q), len(P)
m = [sum(row) for row in M]
assert all(m)
R = (0, 1, 2)
zpair = (0, 1)
# Pick the y pair using the actual limiting vectors. Nonparallelism guarantees a
# nonzero pair; the first formally nonzero polynomial need not be nonzero at logs.
Bn = [sum(M[i][j] * math.log(P[j]) for j in range(nP)) for i in range(nQ)]
mr = [m[i] for i in R]
Br = [Bn[i] for i in R]
xc = [mr[1] * Br[2] - mr[2] * Br[1],
      mr[2] * Br[0] - mr[0] * Br[2],
      mr[0] * Br[1] - mr[1] * Br[0]]
xn = [0.0] * nQ
for kk, ii in enumerate(R):
    xn[ii] = xc[kk]
wn = [sum(xn[i] * M[i][j] for i in range(nQ)) for j in range(nP)]
Dn = [sum(M[i][j] * math.log(Q[i]) for i in range(nQ)) for j in range(nP)]
ypair = max(itertools.combinations(range(nP), 2),
            key=lambda kl: abs(wn[kl[0]] * Dn[kl[1]] - wn[kl[1]] * Dn[kl[0]]))
print('numeric limiting ypair:', ypair, 'primes:', [P[k] for k in ypair],
      'det:', wn[ypair[0]] * Dn[ypair[1]] - wn[ypair[1]] * Dn[ypair[0]])

# A_r(lambda) = sum_k c_k k^lambda. Combining equal k gives an exact test for
# whether this exponential polynomial is identically zero.
coeffs = {}
def add(k, v):
    coeffs[k] = coeffs.get(k, 0) + v
for i, q in enumerate(Q):
    for j, p in enumerate(P):
        v = M[i][j]
        if v:
            add(q * p, v)
            add(q, -v)
            add(p, -v)
            add(1, v)
coeffs = {k: v for k, v in coeffs.items() if v}
print('nonzero combined exponential coefficients:', coeffs)
assert coeffs

# Verify that w0 != 0 using only formal independent b variables. Each printed
# component is a linear polynomial with integer coefficients.
b = sp.symbols('b:' + str(nP))
B = [sum(M[i][j] * b[j] for j in range(nP)) for i in range(nQ)]
mr = [m[i] for i in R]
Br = [B[i] for i in R]
cross = [
    mr[1] * Br[2] - mr[2] * Br[1],
    mr[2] * Br[0] - mr[0] * Br[2],
    mr[0] * Br[1] - mr[1] * Br[0],
]
x0 = [0] * nQ
for k, i in enumerate(R):
    x0[i] = cross[k]
w0 = [sp.expand(sum(x0[i] * M[i][j] for i in range(nQ))) for j in range(nP)]
assert any(v != 0 for v in w0)
expected_w107 = -4*b[0] + 2*b[10] + 2*b[2] + 2*b[5] + 2*b[7] - 4*b[8]
assert sp.expand(w0[1] - expected_w107) == 0
assert 109*137*151*179 != 101**2*167**2
print('exact p=107 nonvanishing certificate checked')
print('formal nonzero w0 components:', [j for j, v in enumerate(w0) if v != 0])
zdet = sp.expand(B[zpair[0]] * m[zpair[1]] - B[zpair[1]] * m[zpair[0]])
assert zdet != 0
print('formal z determinant:', zdet)

mp.mp.dps = 100

def fpower(k, lam):
    return mp.power(k, lam) - 1

def build(r):
    lam = mp.mpf(1) / r
    sl = mp.sqrt(lam)
    alpha = [fpower(q, lam) for q in Q]
    beta = [fpower(p, lam) for p in P]
    A0 = mp.fsum(m[i] * alpha[i] for i in range(nQ))
    Ar = mp.fsum(M[i][j] * alpha[i] * beta[j] for i in range(nQ) for j in range(nP))
    c = [mp.fsum(M[i][j] * beta[j] for j in range(nP)) for i in range(nQ)]
    d = [mp.fsum(M[i][j] * alpha[i] for i in range(nQ)) for j in range(nP)]
    tc = [v / lam for v in c]
    td = [v / lam for v in d]
    # x = m_R cross tc_R
    xr = [
        mr[1] * tc[R[2]] - mr[2] * tc[R[1]],
        mr[2] * tc[R[0]] - mr[0] * tc[R[2]],
        mr[0] * tc[R[1]] - mr[1] * tc[R[0]],
    ]
    x = [mp.mpf(0)] * nQ
    for k, i in enumerate(R):
        x[i] = xr[k]
    assert mp.norm(mr, 2) > 0
    # z on zpair: tc.z = Ar/lambda^2, m.z = 2A0/lambda.
    i, j = zpair
    detz = tc[i] * m[j] - tc[j] * m[i]
    rhsA = Ar / lam**2
    rhs0 = 2 * A0 / lam
    z = [mp.mpf(0)] * nQ
    z[i] = (rhsA * m[j] - tc[j] * rhs0) / detz
    z[j] = (tc[i] * rhs0 - rhsA * m[i]) / detz
    eps = [sl * x[i] + lam * z[i] for i in range(nQ)]
    # W = x^T M + sqrt(lambda) z^T M.
    W = [mp.fsum((x[i] + sl * z[i]) * M[i][j] for i in range(nQ)) for j in range(nP)]
    # y on ypair: W.y = A0/lambda, td.y = 0.
    k, l = ypair
    dety = W[k] * td[l] - W[l] * td[k]
    rhsL = A0 / lam
    y = [mp.mpf(0)] * nP
    y[k] = rhsL * td[l] / dety
    y[l] = -rhsL * td[k] / dety
    eta = [sl * v for v in y]
    # Independent checks of the exact construction and (I)-(III).
    III = mp.fsum(c[i] * eps[i] for i in range(nQ)) - Ar
    meps = mp.fsum(m[i] * eps[i] for i in range(nQ))
    deta = mp.fsum(d[j] * eta[j] for j in range(nP))
    bilin = mp.fsum(M[i][j] * eps[i] * eta[j] for i in range(nQ) for j in range(nP))
    I = 2 * A0 - deta - meps
    II = bilin - A0  # after using I, equivalent to the second original condition
    emax = max([mp.mpf(0)] + [abs(v) for v in eps] + [abs(v) for v in eta])
    return dict(lam=lam, A0=A0, Ar=Ar, eps=eps, eta=eta, x=x, z=z, y=y,
                III=III, I=I, II=II, bilin=bilin, emax=emax,
                detz=detz, dety=dety)

print('\nr, emax, emax*sqrt(r), P_lower_from_measured_emax, Ar, dety, residuals')
H = lambda r: mp.log(mp.power(N, mp.mpf(1) / r) + 1)
for r in [2, 4, 10, 100, 1000, 10000, 1000000, 100000000]:
    d = build(r)
    Pprox = H(r) - mp.log(d['emax'])
    print(r, mp.nstr(d['emax'], 12), mp.nstr(d['emax'] * mp.sqrt(r), 12),
          mp.nstr(Pprox, 12), mp.nstr(d['Ar'], 12), mp.nstr(d['dety'], 12),
          mp.nstr(max(abs(d['III']), abs(d['I']), abs(d['II'])), 5))

# Original (I)-(III), evaluated directly rather than only via the rearrangement.
for r in [10, 1000]:
    d = build(r)
    lam = mp.mpf(1) / r
    alpha = [fpower(q, lam) for q in Q]
    beta = [fpower(p, lam) for p in P]
    eps, eta = d['eps'], d['eta']
    I = mp.fsum(M[i][j] * (alpha[i] - eps[i]) * (1 - eta[j])
                for i in range(nQ) for j in range(nP))
    II = mp.fsum(M[i][j] * (eps[i] * (1 - eta[j]) + (alpha[i] - eps[i]) * eta[j])
                 for i in range(nQ) for j in range(nP))
    III = mp.fsum(M[i][j] * beta[j] * (alpha[i] - eps[i])
                  for i in range(nQ) for j in range(nP))
    print('direct residuals r =', r, ':', mp.nstr(I, 5), mp.nstr(II, 5), mp.nstr(III, 5))
