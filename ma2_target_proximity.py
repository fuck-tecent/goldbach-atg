#!/usr/bin/env python3
"""MA2 §6.2 — numerical check of the proximity no-go for the MA2 §3 character atom.

Setting (port conventions, `atg_type_ii.lean` / `ma2_prime_power.lean`):

    U = floor(N^(1/5)),  a_m = sum_{d | m, d > U} mu(d),  typeIIPairs = {(m,n): U<m, U<n, 2mn<N},
    A_chi(r) = sum_{(m,n) in typeIIPairs, n = r} a_m * chi(m n).

For the principal character chi0 this is the rational integer

    A_chi0(r) = sum_{U < m, 2 m r < N, gcd(m r, N) = 1} a_m
              = S(ceil(N / (2 r))),   S(Y) := sum_{U < m < Y, gcd(m, N) = 1} a_m   (gcd(r,N)=1).

`ma2_target_proximity.lean` (kernel-checked) shows that the closeness required by
`PairVanishes.far`,  ||Y i - a i|| <= exp(H - P),  together with the budget
D + F + 4 + H < theta * P  and  theta <= 1/2,  forces  ||Y i - a i|| < 1/2  in every
coordinate; since A_chi0(r) is an integer, this forces A_chi0(r) in {0,1} (identity lift) or
{0,+-1} (signed lift) for every prime power r of the format.  This script measures how badly
that fails, and checks the two ingredients of the paper-level proof:

  * an explicit m with |a_m| >= 3 and gcd(m,N) = 1 (a jump that no walk confined to {0,+-1}
    can absorb);
  * coverage: prime powers r of the format with ceil(N/(2r)) = m and = m+1.

Usage:  python3 ma2_target_proximity.py [N_min N_max step]
"""
import sys
from math import gcd, isqrt, log, ceil


def moebius_sieve(n):
    """Correct Moebius function mu(1..n) (linear sieve)."""
    mu = [1] * (n + 1)
    is_prime = [True] * (n + 1)
    primes = []
    for i in range(2, n + 1):
        if is_prime[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            if i * p > n:
                break
            is_prime[i * p] = False
            if i % p == 0:
                mu[i * p] = 0
                break
            mu[i * p] = -mu[i]
    return mu, primes


def cutoff(N):
    U = int(round(N ** 0.2))
    while (U + 1) ** 5 <= N:
        U += 1
    while U ** 5 > N:
        U -= 1
    return U


def analyse(N):
    U = cutoff(N)
    amax = N // 2
    mu, primes = moebius_sieve(amax + 2)
    a = [0] * (amax + 1)
    for d in range(U + 1, amax + 1):
        if mu[d]:
            for m in range(d, amax + 1, d):
                a[m] += mu[d]
    S = [0] * (amax + 2)
    for Y in range(1, amax + 2):
        S[Y] = S[Y - 1]
        m = Y - 1
        if m > U and gcd(m, N) == 1:
            S[Y] += a[m]
    # prime powers r of the format: U < r and some m > U with 2 m r < N
    pp = []
    for p in primes:
        if p > amax:
            break
        q = p
        while q <= amax:
            if q > U and 2 * (U + 1) * q < N:
                pp.append(q)
            q *= p
    pp.sort()
    bad01 = bad0pm = 0
    first01 = first0pm = None
    maxabs = 0
    for r in pp:
        if gcd(r, N) != 1:
            continue  # chi0(r) = 0, coordinate is 0
        Y = -(-N // (2 * r))  # ceil(N / (2r))
        if Y > amax + 1:
            continue
        v = S[Y]
        maxabs = max(maxabs, abs(v))
        if v not in (0, 1):
            bad01 += 1
            if first01 is None:
                first01 = (r, Y, v)
        if v not in (0, 1, -1):
            bad0pm += 1
            if first0pm is None:
                first0pm = (r, Y, v)
    # first m with |a_m| >= 3 and gcd(m,N)=1
    jumps = [(m, a[m]) for m in range(U + 1, amax + 1) if abs(a[m]) >= 3 and gcd(m, N) == 1]
    # coverage of ceil(N/(2r)) at the first such m
    cov = None
    if jumps:
        m = jumps[0][0]
        r1 = [r for r in primes if -(-N // (2 * m)) <= r < N / (2 * (m - 1))
              and r > U and gcd(r, N) == 1 and 2 * (U + 1) * r < N]
        r2 = [r for r in primes if -(-N // (2 * (m + 1))) <= r < N / (2 * m)
              and r > U and gcd(r, N) == 1 and 2 * (U + 1) * r < N]
        cov = (m, jumps[0][1], r1[:2], r2[:2],
               any(-(-N // (2 * r)) == m for r in r1),
               any(-(-N // (2 * r)) == m + 1 for r in r2))
    return dict(N=N, U=U, npp=len(pp), bad01=bad01, bad0pm=bad0pm, first01=first01,
                first0pm=first0pm, maxabs=maxabs, jumps=jumps[:3], njumps=len(jumps), cov=cov)


def main():
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    print(f"{'N':>9} {'U':>6} {'#pp':>7} {'A∉{0,1}':>8} {'A∉{0,±1}':>9} {'max|A|':>8} "
          f"{'#|a_m|>=3':>10}  first bad (r, Y, A)")
    first01 = first0pm = None
    nonempty = 0
    for N in range(lo, hi + 1, step):
        if N % 2:
            continue
        d = analyse(N)
        if d['npp'] == 0:
            continue
        nonempty += 1
        print(f"{N:>9} {d['U']:>6} {d['npp']:>7} {d['bad01']:>8} {d['bad0pm']:>9} "
              f"{d['maxabs']:>8} {d['njumps']:>10}  {d['first01']}")
        if first01 is None and d['bad01']:
            first01 = (N, d['first01'])
        if first0pm is None and d['bad0pm']:
            first0pm = (N, d['first0pm'])
        if d['cov'] is not None:
            print(f"          jump m={d['cov'][0]} a_m={d['cov'][1]}  "
                  f"r with ceil(N/2r)=m: {d['cov'][2]} ({d['cov'][4]})  "
                  f"r with ceil(N/2r)=m+1: {d['cov'][3]} ({d['cov'][5]})")
    print(f"\neven N with nonempty format: {nonempty}")
    print(f"first N with some A_chi0(r) not in {{0,1}}:  {first01}")
    print(f"first N with some A_chi0(r) not in {{0,+-1}}: {first0pm}")


if __name__ == "__main__":
    main()
