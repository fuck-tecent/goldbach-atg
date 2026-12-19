"""Independent re-check of MA14.5 (ATG.md lines 5396-5612).

Matrix rebuilt from the MA3 §1 formula with sympy's mobius/isprime (no code shared
with incidence_correct.py or the repository's incidence.py).
"""
import sympy as sp
import mpmath as mp

# ------------------------------------------------------------------ matrix
def build_matrix(N):
    U = int(sp.floor(sp.Integer(N) ** sp.Rational(1, 5)))
    while (U + 1) ** 5 <= N:
        U += 1
    while U ** 5 > N:
        U -= 1
    a = {}
    for m in range(1, N + 1):
        a[m] = sum(int(sp.mobius(d)) for d in sp.divisors(m) if d > U)
    primes = list(sp.primerange(2, N + 1))
    M = {}
    for m in range(U + 1, N // 2 + 1):
        if a[m] == 0:
            continue
        for q in primes:
            n = q
            while n > U and 2 * m * n < N:
                k = N - m * n
                if N // 2 < k < N and sp.isprime(k) and N % k != 0:
                    M[(q, k)] = M.get((q, k), 0) + a[m]
                n *= q
    return U, M

N = 200
U, M = build_matrix(N)
Q = sorted({q for q, p in M})
P = sorted({p for q, p in M})
print('U =', U, ' Q =', Q, ' P =', P)
m = {q: sum(M.get((q, p), 0) for p in P) for q in Q}
print('row sums      :', [m[q] for q in Q])
print('S_M           :', sum(abs(v) for v in M.values()))
print('sum m_q       :', sum(m.values()))
print('sum m_q^2     :', sum(v * v for v in m.values()))
print('entry signs   :', sorted({(1 if v > 0 else -1 if v < 0 else 0) for v in M.values()}))
print('max |entry|   :', max(abs(v) for v in M.values()))

# ------------------------------------------- exact certificate for w0 != 0
# x0 = m_R x B_R  (cross product on R = {3,7,11}), B = M b, b_p = log p
R = [3, 7, 11]
lp = {p: sp.log(p) for p in P}
Bq = {q: sum(M.get((q, p), 0) * lp[p] for p in P) for q in Q}
mr = [sp.Integer(m[q]) for q in R]
Br = [Bq[q] for q in R]
x0 = {}
x0[R[0]] = mr[1] * Br[2] - mr[2] * Br[1]
x0[R[1]] = mr[2] * Br[0] - mr[0] * Br[2]
x0[R[2]] = mr[0] * Br[1] - mr[1] * Br[0]
w0 = {p: sp.expand(sum(x0.get(q, 0) * M.get((q, p), 0) for q in Q)) for p in P}
print('\nw0 nonzero components:', [p for p in P if w0[p] != 0])
claimed = (-4 * sp.log(101) + 2 * sp.log(109) + 2 * sp.log(137)
           + 2 * sp.log(151) + 2 * sp.log(179) - 4 * sp.log(167))
print('w0[107] - claimed =', sp.expand(w0[107] - claimed))
print('109*137*151*179 == 101^2*167^2 ?',
      109 * 137 * 151 * 179 == 101 ** 2 * 167 ** 2)
print('w0.1 =', sp.expand(sum(w0.values())), ' (should be x0.m = 0)')
G = {p: sum(M.get((q, p), 0) * sp.log(q) for q in Q) for p in P}
ell = sum(m[q] * sp.log(q) for q in Q)
print('G.1 - ell =', sp.expand(sum(G.values()) - ell), ' ell =', sp.N(ell, 12))
Qstar = sum(M.get((q, p), 0) * sp.log(q) * sp.log(p) for q in Q for p in P)
print('Q_* = a^T M b =', sp.N(Qstar, 12))

# ------------------------------------------- numeric check on the real matrix
mp.mp.dps = 60
def fp(k, l):
    return mp.power(k, l) - 1

def build(r, R=(3, 7, 11), zpair=(3, 7), ypair=(107, 109)):
    l = mp.mpf(1) / r
    sl = mp.sqrt(l)
    alpha = {q: fp(q, l) for q in Q}
    beta = {p: fp(p, l) for p in P}
    A0v = mp.fsum(m[q] * alpha[q] for q in Q)
    Arv = mp.fsum(M.get((q, p), 0) * alpha[q] * beta[p] for q in Q for p in P)
    c = {q: mp.fsum(M.get((q, p), 0) * beta[p] for p in P) for q in Q}
    d = {p: mp.fsum(M.get((q, p), 0) * alpha[q] for q in Q) for p in P}
    mR = [mp.mpf(m[q]) for q in R]
    tR = [c[q] / l for q in R]
    xr = [mR[1] * tR[2] - mR[2] * tR[1],
          mR[2] * tR[0] - mR[0] * tR[2],
          mR[0] * tR[1] - mR[1] * tR[0]]
    x = {q: mp.mpf(0) for q in Q}
    for k, q in enumerate(R):
        x[q] = xr[k]
    i, j = zpair
    det = (c[i] / l) * m[j] - (c[j] / l) * m[i]
    rhsA, rhs0 = Arv / l ** 2, 2 * A0v / l
    z = {q: mp.mpf(0) for q in Q}
    z[i] = (rhsA * m[j] - (c[j] / l) * rhs0) / det
    z[j] = ((c[i] / l) * rhs0 - rhsA * m[i]) / det
    eps = {q: sl * x[q] + l * z[q] for q in Q}
    Wv = {p: mp.fsum((x[q] + sl * z[q]) * M.get((q, p), 0) for q in Q) for p in P}
    k1, k2 = ypair
    dety = Wv[k1] * (d[k2] / l) - Wv[k2] * (d[k1] / l)
    y = {p: mp.mpf(0) for p in P}
    y[k1] = (A0v / l) * (d[k2] / l) / dety
    y[k2] = -(A0v / l) * (d[k1] / l) / dety
    eta = {p: sl * y[p] for p in P}
    res = {
        'I': mp.fsum(M.get((q, p), 0) * (alpha[q] - eps[q]) * (1 - eta[p])
                     for q in Q for p in P),
        'II': mp.fsum(M.get((q, p), 0) * (eps[q] * (1 - eta[p])
                                          + (alpha[q] - eps[q]) * eta[p])
                      for q in Q for p in P),
        'III': mp.fsum(M.get((q, p), 0) * beta[p] * (alpha[q] - eps[q])
                       for q in Q for p in P),
    }
    emax = max([abs(v) for v in eps.values()] + [abs(v) for v in eta.values()])
    H = mp.log(mp.power(N, mp.mpf(1) / r) + 1)
    return dict(Ar=Arv, A0=A0v, emax=emax, P=H - mp.log(emax), res=res,
                emax_s=emax * mp.sqrt(r))

print('\n     r      max|e_i|      P          A_r           |resid|')
for r in (10 ** 4, 10 ** 6, 10 ** 8):
    d = build(r)
    print('%9d  %-12s  %-10s  %-13s  %s' % (
        r, mp.nstr(d['emax'], 10), mp.nstr(d['P'], 8), mp.nstr(d['Ar'], 8),
        mp.nstr(max(abs(v) for v in d['res'].values()), 3)))
    print('           max|e_i|*sqrt(r) = %s   A_r*r^2 = %s'
          % (mp.nstr(d['emax_s'], 8), mp.nstr(d['Ar'] * r ** 2, 8)))
