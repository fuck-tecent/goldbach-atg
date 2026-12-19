"""Compute the Goldbach incidence matrix M_qp of ATG.md MA3 §1 for small even N,
check it against MA5.3's table, and compute the row sums m_q = sum_p M_qp that
control the Branch-2 R=1 vanishing condition of MA14 L2/L4.

M_qp = sum_{nu,beta>=1, q^nu > U, m > U, m q^nu + p^beta = N,
           N/2 < p^beta < N, (p,N)=1} a_m ,   a_m = sum_{d|m, d>U} mu(d),
U = floor(N^(1/5)).
"""
import sys
from math import isqrt, log
import numpy as np

def sieve(n):
    s = np.ones(n + 1, dtype=bool)
    s[0] = s[1] = False
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = False
    return s

def moebius(n):
    mu = np.ones(n + 1, dtype=np.int64)
    is_prime = np.ones(n + 1, dtype=bool)
    is_prime[0] = is_prime[1] = False
    for i in range(2, n + 1):
        if is_prime[i]:
            mu[i::i] *= -1
            mu[i * i::i * i] = 0
            is_prime[i * i::i * i] = False
    return mu

def divisors(n):
    out = []
    i = 1
    while i * i <= n:
        if n % i == 0:
            out.append(i)
            if i * i != n:
                out.append(n // i)
        i += 1
    return out

def prime_powers_upto(n, is_prime):
    """list of (p, beta, p^beta) with p prime, beta>=1, p^beta <= n"""
    out = []
    for p in range(2, n + 1):
        if not is_prime[p]:
            continue
        v = p
        b = 1
        while v <= n:
            out.append((p, b, v))
            v *= p
            b += 1
    return out

def incidence(N):
    is_prime = sieve(N + 2)
    mu = moebius(N + 2)
    U = int(N ** 0.2)
    while (U + 1) ** 5 <= N:
        U += 1
    while U ** 5 > N:
        U -= 1
    # a_m for m <= N
    a = np.zeros(N + 1, dtype=np.int64)
    for m in range(1, N + 1):
        s = 0
        for d in divisors(m):
            if d > U:
                s += mu[d]
        a[m] = s
    # reflect: for each m > U and each prime power n = q^nu > U with 2mn < N,
    # k = N - mn must be a prime power p^beta with N/2 < k < N and (p,N)=1
    pp = prime_powers_upto(N, is_prime)
    pp.sort(key=lambda x: x[2])
    pp_by_value = {}
    for (p, b, v) in pp:
        pp_by_value.setdefault(v, []).append((p, b))
    M = {}
    for m in range(U + 1, N // 2 + 1):
        if a[m] == 0:
            continue
        for (p, b, v) in pp:
            n = v
            if n <= U:
                continue
            if 2 * m * n >= N:
                break
            k = N - m * n
            if k <= N // 2 or k >= N:
                continue
            if k not in pp_by_value:
                continue
            for (pp_p, pp_b) in pp_by_value[k]:
                if N % pp_p == 0:
                    continue
                key = (p, pp_p)
                M[key] = M.get(key, 0) + int(a[m])
    return U, M

def analyse(N, r=2):
    U, M = incidence(N)
    Q = sorted({q for (q, p) in M})
    P = sorted({p for (q, p) in M})
    rows = {q: 0 for q in Q}
    cols = {p: 0 for p in P}
    S = 0
    nnz = 0
    for (q, p), v in M.items():
        rows[q] += v
        cols[p] += v
        S += abs(v)
        if v:
            nnz += 1
    # MA5.3 quantities with alpha_q = q^(1/r)-1, beta_p = p^(1/r)-1
    alpha = {q: q ** (1.0 / r) - 1 for q in Q}
    beta = {p: p ** (1.0 / r) - 1 for p in P}
    Cq = {q: sum(v * beta[p] for (qq, p), v in M.items() if qq == q) for q in Q}
    A_r = sum(alpha[q] * Cq[q] for q in Q)
    sumC = sum(abs(Cq[q]) for q in Q)
    rho = abs(A_r) / sumC if sumC else float('nan')
    # row-sum data
    mvec = np.array([rows[q] for q in Q], dtype=float)
    qvec = np.array(Q, dtype=float)
    A0_house_lb = (np.sum(mvec ** 2 * qvec ** (2.0 / r)) + np.sum(mvec) ** 2) ** 0.5
    A0_id = sum(rows[q] * alpha[q] for q in Q)
    nonzero_rows = [(q, rows[q]) for q in Q if rows[q] != 0]
    e_lb = (A0_house_lb / S) ** 0.5 if S else float('nan')
    return dict(N=N, U=U, cardQ=len(Q), cardP=len(P), nnz=nnz, S_M=S,
                A_r=A_r, sumC=sumC, rho=rho, A0_identity=A0_id,
                A0_house_lb=A0_house_lb, house_e_lb=e_lb,
                nonzero_rows=len(nonzero_rows), rows=rows)

if __name__ == '__main__':
    print(f"{'N':>7} {'U':>4} {'|Q|':>5} {'|P|':>5} {'nnz':>6} {'S_M':>9} "
          f"{'A_r':>12} {'sum|C_q|':>11} {'rho':>7} {'A0(id)':>11} "
          f"{'house(A0)>=':>12} {'house(e)>=':>10} {'#nz rows':>8}")
    for N in [200, 500, 1000, 2000, 4000, 8000, 20000]:
        d = analyse(N, r=2)
        print(f"{N:>7} {d['U']:>4} {d['cardQ']:>5} {d['cardP']:>5} {d['nnz']:>6} "
              f"{d['S_M']:>9} {d['A_r']:>12.1f} {d['sumC']:>11.1f} {d['rho']:>7.2f} "
              f"{d['A0_identity']:>11.2f} {d['A0_house_lb']:>12.2f} "
              f"{d['house_e_lb']:>10.3f} {d['nonzero_rows']:>8}")
