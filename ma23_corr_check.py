"""Numeric check for MA23 Item 164: the full signed correlation as a sector quantity.

Evidence, not proof.  The kernel-checked file `ma23_corr_encoding.lean` (namespace
`B1B1Port.MA23`, 0 `sorry`, axioms `[propext, Classical.choice, Quot.sound]`) proves the
statements; this script recomputes the SAME definitions by brute force, in Python, to check
that the Lean statements say what the milestone text says they say.

Definitions mirrored from the Lean development
---------------------------------------------
`ma4_root_degree.lean`
    splitPower n j a b i = coeff_j( prod_k (a(i_k) + X * b(i_k)) )
    splitDot   f j a b   = sum_i f(i) * splitPower n j a b i
`ma20_literal_encoding.lean`
    baseDeg = (single () 1, 0)   ~  (1, 0)      dirDeg = (0, single () 1)  ~  (0, 1)
    literalCharArray U N : coeff l d = bridgeA U N l at baseDeg, bridgeB N l at dirDeg, else 0
`ma10_bridge.lean`
    Dchi U N chi = sum_{(m,n) in typeIIPairs U N} a_U(m) * Lambda(n) * chi(m*n mod N)
    Pchi N chi   = sum_{s in reflectedRange N} Lambda(s) * chi(s mod N)
    bridgeA U N (some chi) = Dchi U N chi,  bridgeA U N none = 1
    bridgeB N   (some chi) = conj(Pchi N chi), bridgeB N none = 0
    charSign N chi = +1 if chi(-1) = 1 else -1
    signProbe sign n i = sum_chi sum_{s in powersetCard 2 (Fin n)} [i = signTuple chi s] * sign chi
`ma23_corr_encoding.lean`
    sectorSum a w d = sum_{z = (i, word)} w(i) * a.sector n d z,  a.sector n d (i, word)
                    = prod_k a.coeff (i_k) (word_k),  word : Fin n -> Deg Unit Unit, sum = d
    splitDeg n = (n-1) * baseDeg + dirDeg
    corrArrayOf N a : coeff () e = sum_chi charSign(chi) * a(chi, baseDeg) * a(chi, dirDeg) at
                       e = corrDeg = baseDeg + dirDeg, else 0
    corrKernel : the diagonal contraction of the two-copy product (a.prod a) with multiplier
                 charSign on the diagonal label pair and source degree baseDeg (+) dirDeg
    nCopyKernel : the same over the degree tuples of all words of total degree splitDeg n

Checks
  1. sectorSum_twoDegArray: for random complex two-degree data and random integer weights,
        sectorSum(twoDegArray A B, w, splitDeg n) == splitDot w 1 A B            (n = 0..4)
  2. MA10 bridge (the arithmetic side of the encoding), for small even N:
        sum_chi chi(-1) * Dchi * conj(Pchi) == phi(N) * T^x(U, N)
  3. corrArray_sector / corrArrayOf_coeff_eq_kernel: the double kernel sum over ALL label pairs
        == phi(N) * T^x(U, N)
  4. sectorSum_literalCharArray: the brute-force sign-weighted sector sum of the Item 159 array
        == n(n-1) * phi(N) * T^x(U, N)                                            (n = 1..3)
  5. nCorrArray_sector: the same value; the n-copy kernel sum of `nCorrArrayOf_coeff_eq_kernel`
        is literally the same double sum (the kernel keeps exactly the degree tuples of the words
        of total degree splitDeg n), so check 4 checks it as well.
"""
import cmath
import itertools
import math
import random

TOL = 1e-9
BASE = (1, 0)
DIR = (0, 1)


# --------------------------------------------------------------------------- algebra

def splitPower(n, j, a, b, i):
    """coeff_j of prod_k (a(i_k) + X * b(i_k))."""
    poly = [1 + 0j]
    for k in range(n):
        ak, bk = a(i[k]), b(i[k])
        new = [0j] * (len(poly) + 1)
        for idx, c in enumerate(poly):
            new[idx] += c * ak
            new[idx + 1] += c * bk
        poly = new
    return poly[j] if j < len(poly) else 0j


def splitDot(f, n, j, a, b, labels):
    return sum(f(i) * splitPower(n, j, a, b, i) for i in itertools.product(labels, repeat=n))


def twoDegCoeff(A, B, l, d):
    if d == BASE:
        return A(l)
    if d == DIR:
        return B(l)
    return 0j


def splitDeg(n):
    """(n-1) * baseDeg + dirDeg as a pair (row multiplicity, tap multiplicity)."""
    return (max(n - 1, 0), 1)


def words(n, total):
    """All w : Fin n -> Deg Unit Unit ~ N x N with sum w = total."""
    r_tot, t_tot = total
    out = []
    cells = list(itertools.product(range(r_tot + 1), range(t_tot + 1)))
    for tup in itertools.product(cells, repeat=n):
        if sum(x[0] for x in tup) == r_tot and sum(x[1] for x in tup) == t_tot:
            out.append(tup)
    return out


def sectorSum(A, B, w, n, labels):
    """The w-weighted sum of the n-copy sector values of the two-degree array (A, B)."""
    ws = words(n, splitDeg(n))
    s = 0j
    for i in itertools.product(labels, repeat=n):
        wi = w(i)
        if wi == 0:
            continue
        inner = 0j
        for wd in ws:
            p = 1 + 0j
            for k in range(n):
                p *= twoDegCoeff(A, B, i[k], wd[k])
            inner += p
        s += wi * inner
    return s


# --------------------------------------------------------------------------- arithmetic

def moebius_table(n):
    mu = [1] * (n + 1)
    prime = [True] * (n + 1)
    for p in range(2, n + 1):
        if prime[p]:
            for k in range(p, n + 1, p):
                prime[k] = False
                mu[k] = -mu[k]
            p2 = p * p
            for k in range(p2, n + 1, p2):
                mu[k] = 0
    return mu


def vonMangoldt_table(n):
    lam = [0.0] * (n + 1)
    for p in range(2, n + 1):
        if all(p % q for q in range(2, int(p ** 0.5) + 1)):
            pk, k = p, 1
            while pk <= n:
                lam[pk] = math.log(p)
                pk *= p
    return lam


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def truncatedMoebius(U, m, mu):
    return sum(mu[d] for d in divisors(m) if d > U)


def typeIIPairs(U, N):
    return [(m, n) for m in range(N + 1) for n in range(N + 1)
            if U < m and U < n and 2 * (m * n) < N]


def reflectedRange(N):
    return [s for s in range(N + 1) if N // 2 < s < N]


def cutU(N):
    u = 0
    while (u + 1) ** 5 <= N:
        u += 1
    return u


def characters(N):
    """All Dirichlet characters of ZMod N, as dicts on the units (0 on non-units)."""
    G = units(N)
    m = len(G)
    if m == 0:
        return []

    def order(g):
        x, k = 1, 1
        while True:
            x = (x * g) % N
            if x == 1:
                return k
            k += 1

    gens, H = [], {1}
    for g in G:
        if g not in H:
            gens.append(g)
            H = {(h * pow(g, k, N)) % N for h in H for k in range(order(g))}
    rep = {1: []}
    frontier = [1]
    while frontier:
        new = []
        for g in frontier:
            for j, h in enumerate(gens):
                gh = (g * h) % N
                if gh not in rep:
                    rep[gh] = rep[g] + [j]
                    new.append(gh)
        frontier = new
    chars = []
    for imgs in itertools.product(range(m), repeat=len(gens)):
        f = {g: cmath.exp(2j * math.pi * sum(imgs[j] for j in rep[g]) / m) for g in G}
        if all(abs(f[(g * h) % N] - f[g] * f[h]) < TOL for g in G for h in G):
            chars.append(f)
    return chars


def units(N):
    return [x for x in range(1, N) if math.gcd(x, N) == 1]


def chi_at(f, N, x):
    return f.get(x % N, 0j)


# --------------------------------------------------------------------------- checks

def check1():
    print("=" * 78)
    print("1. sectorSum_twoDegArray: the sector sum is the split-power pairing")
    print("=" * 78)
    random.seed(164)
    labels = [None, 'c0', 'c1', 'c2']
    ok = True
    for n in range(0, 5):
        A = {l: complex(random.uniform(-2, 2), random.uniform(-2, 2)) for l in labels}
        B = {l: complex(random.uniform(-2, 2), random.uniform(-2, 2)) for l in labels}
        wtab = {i: random.randint(-3, 3) for i in itertools.product(labels, repeat=n)}
        lhs = sectorSum(lambda l: A[l], lambda l: B[l], lambda i: wtab[i], n, labels)
        rhs = splitDot(lambda i: wtab[i], n, 1, lambda l: A[l], lambda l: B[l], labels)
        good = abs(lhs - rhs) < TOL
        ok &= good
        print(f"   n = {n}: sectorSum = {lhs.real:+.12f} {lhs.imag:+.12f}i   "
              f"splitDot = {rhs.real:+.12f} {rhs.imag:+.12f}i   {'OK' if good else 'MISMATCH'}")
    return ok


def arithmetic_data(N):
    mu = moebius_table(N)
    lam = vonMangoldt_table(N)
    U = cutU(N)
    pairs = typeIIPairs(U, N)
    refl = reflectedRange(N)
    chars = characters(N)
    aU = {m: truncatedMoebius(U, m, mu) for m in range(1, N + 1)}
    D = {c: sum(aU[m] * lam[n] * chi_at(f, N, m * n) for (m, n) in pairs)
         for c, f in enumerate(chars)}
    P = {c: sum(lam[s] * chi_at(f, N, s) for s in refl) for c, f in enumerate(chars)}
    sign = {c: (1 if abs(chi_at(f, N, -1) - 1) < TOL else -1) for c, f in enumerate(chars)}
    Tx = sum(aU[m] * lam[n] * lam[N - m * n] for (m, n) in pairs
             if math.gcd(N - m * n, N) == 1)
    return U, chars, D, P, sign, Tx


def check2(Ns):
    print()
    print("=" * 78)
    print("2. MA10 bridge: sum_chi chi(-1) D_chi conj(P_chi) = phi(N) T^x(U, N)")
    print("=" * 78)
    ok = True
    for N in Ns:
        U, chars, D, P, sign, Tx = arithmetic_data(N)
        lhs = sum(sign[c] * D[c] * P[c].conjugate() for c in range(len(chars)))
        rhs = len(chars) * Tx
        good = abs(lhs - rhs) < 1e-7
        ok &= good
        print(f"   N = {N:3d}  U = {U}  #chars = {len(chars):2d}  "
              f"sum = {lhs.real:+.9f}   phi(N) T^x = {rhs:+.9f}   {'OK' if good else 'MISMATCH'}")
    return ok


def check3(Ns):
    print()
    print("=" * 78)
    print("3. corrArray_sector: the diagonal kernel sum over ALL label pairs")
    print("=" * 78)
    ok = True
    for N in Ns:
        U, chars, D, P, sign, Tx = arithmetic_data(N)
        labels = [None] + list(range(len(chars)))

        def A(l, D=D):
            return 1 + 0j if l is None else D[l]

        def B(l, P=P):
            return 0j if l is None else P[l].conjugate()

        # (a.prod a).coeff (l1, l2) pairDeg = A(l1) * B(l2); kernel = [l1 = l2] * signOf(l1)
        def signOf(l, sign=sign):
            return 0 if l is None else sign[l]

        total = 0j
        for l1 in labels:
            for l2 in labels:
                k = signOf(l1) if l1 == l2 else 0
                total += A(l1) * B(l2) * k
        rhs = len(chars) * Tx
        good = abs(total - rhs) < 1e-7
        ok &= good
        print(f"   N = {N:3d}: kernel sum = {total.real:+.9f}   phi(N) T^x = {rhs:+.9f}   "
              f"{'OK' if good else 'MISMATCH'}")
    return ok


def signProbe(n, labels, chars, sign):
    """signProbe (charSign N) n, by brute force over characters and 2-subsets of Fin n."""
    subs = list(itertools.combinations(range(n), 2))

    def probe(i):
        s = 0
        for c in range(len(chars)):
            for sub in subs:
                tup = tuple(c if k in sub else None for k in range(n))
                if tup == i:
                    s += sign[c]
        return s
    return probe


def check4_5(Ns, ns):
    print()
    print("=" * 78)
    print("4./5. sectorSum_literalCharArray and nCorrArray_sector: the n-copy forms")
    print("=" * 78)
    ok = True
    for N in Ns:
        U, chars, D, P, sign, Tx = arithmetic_data(N)
        labels = [None] + list(range(len(chars)))
        A = lambda l: 1 + 0j if l is None else D[l]
        B = lambda l: 0j if l is None else P[l].conjugate()
        for n in ns:
            probe = signProbe(n, labels, chars, sign)
            lhs = sectorSum(A, B, probe, n, labels)
            rhs = n * (n - 1) * len(chars) * Tx
            good = abs(lhs - rhs) < 1e-7
            ok &= good
            print(f"   N = {N:3d}  n = {n}: sector sum = {lhs.real:+.9f}   "
                  f"n(n-1) phi(N) T^x = {rhs:+.9f}   {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == '__main__':
    allok = check1()
    allok &= check2([12, 20, 24, 30, 36, 40, 42, 48, 50, 60])
    allok &= check3([12, 20, 24, 30, 36, 40, 42, 48, 50, 60])
    allok &= check4_5([20, 40, 42], [1, 2, 3])
    print()
    print("ALL CHECKS PASSED" if allok else "SOME CHECK FAILED")
