"""Independent correct Möbius/incidence computation for MA14 L2c checks."""
from math import isqrt
from collections import Counter


def moebius_upto(n):
    mu = [1] * (n + 1)
    prime = [True] * (n + 1)
    if n >= 0:
        prime[0] = False
    if n >= 1:
        prime[1] = False
    for p in range(2, n + 1):
        if not prime[p]:
            continue
        for k in range(p, n + 1, p):
            prime[k] = False if k > p else prime[k]
            mu[k] = -mu[k]
        pp = p * p
        for k in range(pp, n + 1, pp):
            mu[k] = 0
    return mu


def divisors(m):
    small = []
    large = []
    for d in range(1, isqrt(m) + 1):
        if m % d == 0:
            small.append(d)
            if d * d != m:
                large.append(m // d)
    return small + large[::-1]


def incidence(N):
    mu = moebius_upto(N)
    prime = [True] * (N + 1)
    prime[0] = prime[1] = False
    for p in range(2, isqrt(N) + 1):
        if prime[p]:
            for k in range(p * p, N + 1, p):
                prime[k] = False
    U = int(N ** 0.2)
    while (U + 1) ** 5 <= N:
        U += 1
    while U ** 5 > N:
        U -= 1
    a = [0] * (N + 1)
    for m in range(1, N + 1):
        a[m] = sum(mu[d] for d in divisors(m) if d > U)
    pp_by_value = {}
    for p in range(2, N + 1):
        if not prime[p]:
            continue
        v = p
        beta = 1
        while v <= N:
            pp_by_value.setdefault(v, []).append((p, beta))
            v *= p
            beta += 1
    pp = sorted(pp_by_value)
    M = {}
    for m in range(U + 1, N // 2 + 1):
        if a[m] == 0:
            continue
        for n in pp:
            if n <= U:
                continue
            if 2 * m * n >= N:
                break
            k = N - m * n
            if k <= N // 2 or k >= N or k not in pp_by_value:
                continue
            for p, beta in pp_by_value[k]:
                if N % p == 0:
                    continue
                # n is a prime power q^nu; recover q.
                for q, nu in pp_by_value[n]:
                    key = (q, p)
                    M[key] = M.get(key, 0) + a[m]
    return U, M, a, mu


if __name__ == '__main__':
    import sympy as sp
    for N in [200, 500, 1000, 2000, 8000]:
        U, M, a, mu = incidence(N)
        assert all(mu[i] == sp.mobius(i) for i in range(1, N + 1))
        rows = {}
        for (q, p), v in M.items():
            rows[q] = rows.get(q, 0) + v
        print(N, 'U', U, 'M', Counter('+' if v > 0 else '-' if v < 0 else '0' for v in M.values()),
              'rows', Counter('+' if v > 0 else '-' if v < 0 else '0' for v in rows.values()),
              'range', (min(M.values()), max(M.values())), 'sum', sum(rows.values()))
        if N <= 1000:
            print(' row data', sorted(rows.items()))
