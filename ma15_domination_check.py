"""Numerical sanity check of the general domination statement (MA15 §5):

For any probe and any data with the size package of `norm_splitDot_step`, if the full
perturbation family vanishes at order R, then

    V := splitDot f 1 a b = sum_{m >= R} gamma_{1m},
    |V| <= e^{nD + Fn + nH} * n * 6^{n-1}/2 * e^{-RP},

and `norm_splitDot_step` gives |V| <= e^{n(D+F+4+H) - (theta'-theta) n P}.  The ratio is
at least 2 e^{4n}/(n 6^{n-1}) > 1, so the library bound is never sharp.

The identities are checked exactly (rational arithmetic on a small alphabet); the bounds are
checked as inequalities on the actual numbers.
"""
import itertools
import math
import random
from fractions import Fraction as F

random.seed(11)

CH = ['c0', 'c1', 'c2', 'u']


def split_dot(f, n, j, a, b):
    """splitDot f j a b = sum_i f(i) * [X^j] prod_k (a(i_k) + X b(i_k))"""
    tot = F(0)
    for tup in itertools.product(CH, repeat=n):
        if f.get(tup, 0) == 0:
            continue
        poly = [F(1)]
        for idx in tup:
            na = [x * a[idx] for x in poly] + [F(0)]
            nb = [x * b[idx] for x in poly] + [F(0)]
            poly = [na[k] + (nb[k - 1] if k >= 1 else F(0)) for k in range(len(na))]
        tot += f[tup] * (poly[j] if j < len(poly) else F(0))
    return tot


def bivariate(f, n, c, b, e):
    """coefficients gamma_{j,m} of F(c + z b + s e)"""
    gam = {}
    for tup in itertools.product(CH, repeat=n):
        w = f.get(tup, 0)
        if w == 0:
            continue
        poly = {(0, 0): F(1)}
        for idx in tup:
            nxt = {}
            for (j, m), v in poly.items():
                nxt[(j, m)] = nxt.get((j, m), F(0)) + v * c[idx]
                nxt[(j + 1, m)] = nxt.get((j + 1, m), F(0)) + v * b[idx]
                nxt[(j, m + 1)] = nxt.get((j, m + 1), F(0)) + v * e[idx]
            poly = nxt
        for k, v in poly.items():
            gam[k] = gam.get(k, F(0)) + w * v
    return gam


def main():
    n = 4
    # a probe supported on tuples carrying c0 and c1 in the first two positions, so that the
    # MA14.3-type degenerate perturbation e = a on {c0, c1} gives order-2 vanishing
    f = {}
    for tup in itertools.product(CH, repeat=n):
        if tup[0] in ('c0', 'c1') and tup[1] in ('c0', 'c1') and tup[0] != tup[1] \
                and all(x == 'u' for x in tup[2:]):
            f[tup] = F(random.randint(-2, 2))
    a = {k: F(random.randint(-6, 6)) for k in CH}
    b = {k: F(random.randint(-6, 6)) for k in CH}
    e = {k: (a[k] if k in ('c0', 'c1') else F(0)) for k in CH}
    c = {k: a[k] - e[k] for k in CH}

    gam = bivariate(f, n, c, b, e)
    # check the plane lemma: family vanishing at order R  <=>  gamma_{j,m} = 0 for j+m <= R
    for R in [0, 1, 2]:
        low = all(gam.get((j, m), F(0)) == 0 for j in range(n + 1) for m in range(n + 1)
                  if j + m <= R)
        fam = all(split_dot(f, n, j, c, {k: b[k] + t * e[k] for k in CH}) == 0
                  for j in range(R + 1) for t in [F(0), F(1), F(-1), F(2), F(3), F(-5)])
        print(f"  R={R}: bivariate low terms vanish: {low}   family J_j(t)=0 (4 values of t): {fam}"
              f"   agree: {low == fam}")

    # the identity  V = sum_{m >= R} gamma_{1,m}  when the vanishing holds at order R
    V = split_dot(f, n, 1, a, b)
    print(f"  V = splitDot f 1 a b = {V}")
    for R in [0, 1, 2]:
        low = all(gam.get((j, m), F(0)) == 0 for j in range(n + 1) for m in range(n + 1)
                  if j + m <= R)
        if not low:
            continue
        rhs = sum(gam.get((1, m), F(0)) for m in range(n + 1) if m >= R)
        print(f"  order R={R} vanishing: sum_{{m>=R}} gamma_1m = {rhs}   equal to V: {rhs == V}")

    # the size package and the two bounds
    H = math.log(max(max(abs(float(a[k])) for k in CH), max(abs(float(b[k])) for k in CH), 1.0))
    Fh = math.log(max(1.0, max(abs(float(v)) for v in f.values())))
    cardI = len(CH)
    D = math.log(cardI)
    rho = max(abs(float(e[k])) for k in CH)
    P = H - math.log(rho) if rho > 0 else float('inf')
    for R in [1, 2]:
        low = all(gam.get((j, m), F(0)) == 0 for j in range(n + 1) for m in range(n + 1)
                  if j + m <= R)
        if not low:
            continue
        direct = math.exp(n * D + n * Fh + n * H) * n * 6 ** (n - 1) / 2 * math.exp(-R * P)
        # framework: theta n >= 1, theta' n in [R, R+1)  =>  Delta n < R
        Delta_n = R - 0.01
        frame = math.exp(n * (D + Fh + 4 + H) - Delta_n * P)
        print(f"  R={R}: |V| = {abs(float(V)):.4g}   direct bound = {direct:.4g}"
              f"   framework bound = {frame:.4g}   framework/direct = {frame / direct:.3f}"
              f"   direct valid: {abs(float(V)) <= direct}")
        print(f"        predicted ratio floor 2*e^(4n)/(n*6^(n-1)) = "
              f"{2 * math.exp(4 * n) / (n * 6 ** (n - 1)):.3f}")


main()
