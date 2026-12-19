"""Exact (rational) check of MA14.5 §1 and §2 on random data.

§1: (I)-(III)  <=>  c.eps = A_r,  eps^T M eta = A0,  d.eta + m.eps = 2 A0
§2: the construction eps = s x + lam z, eta = s y (delta = 0) satisfies them exactly.
All arithmetic is exact (fractions.Fraction); the identities are polynomial, so
random exact instances are a sound check of the algebra.
"""
import random
from fractions import Fraction as Fr

random.seed(11)

def dot(u, v):
    return sum(a * b for a, b in zip(u, v))

def matvec(M, v):
    return [dot(row, v) for row in M]

def transpose(M):
    return [[M[i][j] for i in range(len(M))] for j in range(len(M[0]))]

def cross(u, v):
    return [u[1] * v[2] - u[2] * v[1],
            u[2] * v[0] - u[0] * v[2],
            u[0] * v[1] - u[1] * v[0]]

def rnd(lo=-5, hi=5):
    return Fr(random.randint(lo, hi), random.randint(1, 6))

def run(nq, np_):
    M = [[rnd() for _ in range(np_)] for _ in range(nq)]
    al = [rnd(1, 9) for _ in range(nq)]
    be = [rnd(1, 9) for _ in range(np_)]
    s = rnd(1, 4)
    lam = s * s            # s = sqrt(lambda), as in the milestone
    ones = [Fr(1)] * np_
    m = matvec(M, ones)
    c = matvec(M, be)
    d = matvec(transpose(M), al)
    A0 = dot(m, al)
    Ar = dot(al, matvec(M, be))

    # ---- §1: equivalence of the three-equation form with (I)-(III)
    for _ in range(20):
        ep = [rnd() for _ in range(nq)]
        et = [rnd() for _ in range(np_)]
        u = [al[i] - ep[i] for i in range(nq)]
        v = [1 - et[j] for j in range(np_)]
        I = sum(M[i][j] * u[i] * v[j] for i in range(nq) for j in range(np_))
        II = sum(M[i][j] * (ep[i] * v[j] + u[i] * et[j])
                 for i in range(nq) for j in range(np_))
        III = sum(M[i][j] * be[j] * u[i] for i in range(nq) for j in range(np_))
        bilin = sum(M[i][j] * ep[i] * et[j] for i in range(nq) for j in range(np_))
        assert (I + II) == (A0 - bilin)                       # bilinear identity
        assert I == A0 - dot(d, et) - dot(m, ep) + bilin     # (I) before using bilin
        assert III == Ar - dot(c, ep)                         # (III) in three-eq form
        assert II == dot(m, ep) + dot(d, et) - 2 * bilin
        three_eq = (dot(c, ep) == Ar and bilin == A0
                    and dot(d, et) + dot(m, ep) == 2 * A0)
        assert three_eq == (I == 0 and II == 0 and III == 0)

    # ---- §2: the construction
    R = list(range(3))
    mR = [m[i] for i in R]
    tR = [c[i] / lam for i in R]
    xr = cross(mR, tR)
    x = [Fr(0)] * nq
    for k, i in enumerate(R):
        x[i] = xr[k]
    assert dot(m, x) == 0 and dot(c, x) == 0
    i, j = 0, 1
    ti, tj, mi, mj = c[i] / lam, c[j] / lam, m[i], m[j]
    det = ti * mj - tj * mi
    assert det != 0
    rhsA, rhs0 = Ar / lam ** 2, 2 * A0 / lam
    z = [Fr(0)] * nq
    z[i] = (rhsA * mj - tj * rhs0) / det
    z[j] = (ti * rhs0 - rhsA * mi) / det
    ep = [s * x[k] + lam * z[k] for k in range(nq)]
    W = [sum((x[k] + s * z[k]) * M[k][l] for k in range(nq)) for l in range(np_)]
    k1, k2 = 0, 1
    dety = W[k1] * (d[k2] / lam) - W[k2] * (d[k1] / lam)
    assert dety != 0
    y = [Fr(0)] * np_
    y[k1] = (A0 / lam) * (d[k2] / lam) / dety
    y[k2] = -(A0 / lam) * (d[k1] / lam) / dety
    et = [s * v for v in y]

    assert dot(c, ep) == Ar
    assert dot(m, ep) == 2 * A0
    assert sum(M[a][b] * ep[a] * et[b] for a in range(nq) for b in range(np_)) == A0
    assert dot(d, et) == 0
    # original (I)-(III), delta = 0
    u = [al[a] - ep[a] for a in range(nq)]
    v = [1 - et[b] for b in range(np_)]
    assert sum(M[a][b] * u[a] * v[b] for a in range(nq) for b in range(np_)) == 0
    assert sum(M[a][b] * (ep[a] * v[b] + u[a] * et[b])
               for a in range(nq) for b in range(np_)) == 0
    assert sum(M[a][b] * be[b] * u[a] for a in range(nq) for b in range(np_)) == 0

for trial in range(300):
    run(random.choice([3, 4, 5]), random.choice([3, 4, 5]))
print('MA14.5 §1 equivalence and §2 construction: exact on 300 random instances: OK')
