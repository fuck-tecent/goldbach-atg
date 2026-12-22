"""Numerical check for the character-model no-go (ATG node `rank-one-hvan`, MA15).

For the actual character data of the MA1 §5 / MA8 / MA10 model

    D_chi = sum_{m,n>U, 2mn<N} a_m * Lambda(n) * chi(mn)
    P_chi = sum_{N/2<s<N} Lambda(s) * chi(s)
    S_N   = sum_chi chi(-1) * D_chi * conj(P_chi)   =  phi(N) * T^x(N)

we evaluate

  * the bridge readout  n(n-1) * S_N  and its relation to  phi(N) * T^x(N);
  * |Q| = |sum_chi chi(-1) conj(P_chi)^2|, whose nonvanishing forbids order R >= 2
    in the non-padding branch;
  * the R = 1 identity forced by the full perturbation-family vanishing,
        S_N = sum_chi chi(-1) * eps_chi * conj(P_chi),
    hence the forced lower bound  ||eps||_inf >= |S_N| / sum_chi |P_chi|,
    and the resulting upper bound  P <= H - log ||eps||_inf  on the proximity parameter
    of `norm_splitDot_step`;
  * the proximity the framework would need,
        P >= (n(D+F+4+H) - log(n(n-1)*phi(N)*eps*N)) / (n*Delta);
  * the padding branch  delta = 1, where  P <= H  unconditionally.

Nothing here is an input to the Lean development; it only displays the gap on actual data.
"""
import cmath
import math
import sys
from itertools import product


def sieve(n):
    is_p = [True] * (n + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if is_p[i]:
            for j in range(i * i, n + 1, i):
                is_p[j] = False
    return is_p


def mobius(n):
    m, d, x = 1, 2, n
    while d * d <= x:
        if x % d == 0:
            x //= d
            if x % d == 0:
                return 0
            m = -m
        d += 1
    if x > 1:
        m = -m
    return m


def von_mangoldt_table(n, is_p):
    lam = [0.0] * (n + 1)
    for p in range(2, n + 1):
        if not is_p[p]:
            continue
        lp = math.log(p)
        x = p
        while x <= n:
            lam[x] = lp
            x *= p
    return lam


def all_homs(N, units):
    order = {}
    for a in units:
        x, k = a % N, 1
        while x != 1:
            x = (x * a) % N
            k += 1
        order[a] = k
    gens = []
    H = {1}
    for a in sorted(units, key=lambda u: -order[u]):
        new = set()
        for h in H:
            x = h
            for _ in range(order[a]):
                x = (x * a) % N
                new.add(x)
        if not new.issubset(H):
            gens.append(a)
            H |= new
    homs = []
    choices = [[cmath.exp(2j * math.pi * k / order[g]) for k in range(order[g])] for g in gens]
    for vals in product(*choices):
        val = {1: 1 + 0j}
        stack = [1]
        ok = True
        while stack and ok:
            r = stack.pop()
            for g, vg in zip(gens, vals):
                rr = (r * g) % N
                vv = val[r] * vg
                if rr in val:
                    if abs(val[rr] - vv) > 1e-9:
                        ok = False
                        break
                else:
                    val[rr] = vv
                    stack.append(rr)
        if ok and len(val) == len(units):
            homs.append(val)
    return homs


def main(N):
    U = int(N ** 0.2)
    is_p = sieve(N)
    lam = von_mangoldt_table(N, is_p)
    a_m = [0] * (N + 1)
    for m in range(1, N + 1):
        s, d = 0, 1
        while d * d <= m:
            if m % d == 0:
                if d > U:
                    s += mobius(d)
                if d != m // d and m // d > U:
                    s += mobius(m // d)
            d += 1
        a_m[m] = s

    # residue weights W[r] = sum_{m,n>U, 2mn<N, mn = r mod N} a_m Lambda(n)
    W = [0.0] * N
    for m in range(U + 1, N):
        if a_m[m] == 0:
            continue
        for n in range(U + 1, N):
            if 2 * m * n >= N:
                break
            if lam[n] != 0.0:
                W[(m * n) % N] += a_m[m] * lam[n]
    # the reflected sums P_chi use the weights of s in (N/2, N)
    Ls = [0.0] * N
    for s in range(N // 2 + 1, N):
        if lam[s] != 0.0:
            Ls[s % N] += lam[s]

    units = [a for a in range(1, N) if math.gcd(a, N) == 1]
    phi = len(units)
    chars = all_homs(N, units)
    assert len(chars) == phi, (len(chars), phi)

    D = [sum(W[r] * ch[r] for r in units) for ch in chars]
    P = [sum(Ls[r] * ch[r] for r in units) for ch in chars]
    S_N = sum(ch[N - 1] * d * p.conjugate() for ch, d, p in zip(chars, D, P))
    Q = sum(ch[N - 1] * (p.conjugate() ** 2) for ch, p in zip(chars, P))

    # direct T^x
    Tx = 0.0
    for m in range(U + 1, N):
        if a_m[m] == 0:
            continue
        for n in range(U + 1, N):
            if 2 * m * n >= N:
                break
            if lam[n] == 0.0:
                continue
            r = N - m * n
            if r > 0 and math.gcd(r, N) == 1 and lam[r] != 0.0:
                Tx += a_m[m] * lam[n] * lam[r]

    maxA = max(abs(d) for d in D)
    maxB = max(abs(p) for p in P)
    sumB = sum(abs(p) for p in P)
    H = math.log(max(maxA, maxB, 1.0))
    Dpar = math.log(phi + 1)
    print(f"N = {N}, U = {U}, phi = {phi}")
    print(f"  |S_N| = {abs(S_N):.6f}    phi*|T^x| = {phi * abs(Tx):.6f}    "
          f"rel.err = {abs(abs(S_N) - phi * abs(Tx)) / max(1e-12, phi * abs(Tx)):.2e}")
    print(f"  |Q| = |sum_chi chi(-1) conj(P_chi)^2| = {abs(Q):.6f}  "
          f"(nonzero => order R >= 2 impossible for delta != 1)")
    print(f"  max|A_chi| = {maxA:.3f},  max|P_chi| = {maxB:.3f},  "
          f"H = {H:.4f},  D = log(card I) = {Dpar:.4f}")
    rho = abs(S_N) / sumB
    Pmax = H - math.log(rho)
    print(f"  R = 1 identity forces ||eps||_inf >= |S_N|/sum_chi|P_chi| = {rho:.6f}")
    print(f"  hence P <= H - log||eps|| = {Pmax:.4f}")
    for n in [2, 3, 5]:
        for Delta in [0.1, 0.5]:
            need = (n * (Dpar + 4 + H) - math.log(n * (n - 1) * phi * 0.1 * N)) / (n * Delta)
            print(f"    n={n}, Delta={Delta}: norm_splitDot_step needs P >= {need:.3f}"
                  f"   (gap {need - Pmax:+.3f})")
    print(f"  padding branch delta = 1: P <= H = {H:.4f} unconditionally")


if __name__ == '__main__':
    for N in [int(x) for x in sys.argv[1:]] or [200, 1000]:
        main(N)
        print()
