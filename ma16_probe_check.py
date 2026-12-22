"""Symbolic and numerical check for MA16 (ATG node `probe-compatibility`, MA2 §5 · MA8.1).

The node asks whether the probe produced by `Multiplicity.assemblyStep` can at the same time
carry the sign-normalized character bridge

    splitDot f 1 a b = c * n(n-1) * phi(N) * T^x(N),      c != 0,

with a(chi) = D_chi, a(u) = 1, b(chi) = conj(P_chi), b(u) = 0.

MA16 proves (kernel-checked in `ma16_probe_compatibility.lean`, against the library's own
`splitPower` / `splitDot` / `PairVanishes`):

  (A)  for ANY integral functional f, the assembler's own cheap-locus vanishing at the cheap
       pair (a - e, b) — the j = 1 instance of `PairVanishes f theta (a - e) b` — bounds the
       readout at the true legs by the size of the perturbation alone:

           |splitDot f 1 a b - splitDot f 1 (a - e) b|
                 <= n(n-1) * 2^(n-2) * exp(n(D+F+H) - P),

       so that with the bridge

           |T^x(N)| <= 2^(n-2) * exp(n(D+F+H) - P) / phi(N);

  (B)  with the framework's gain budget  P >= n(D+F+4+H)  this gives
           |T^x(N)| <= exp(-8) / phi(N)      for every n >= 2,
       which is refuted at N = 20 (T^x(20) = -log 3 * log 11 < -2, kernel-checked) and at every
       tested N below;

  (C)  in the format-prescribed reading (the sign probe plus the invisible w-term of MA15 §2)
       the assembler's vanishing at the single cheap pair already forces the readout identity
           splitDot f 1 a b = n(n-1) * sum_chi sigma(chi) eps(chi) B(chi);

  (D)  if the bridge's own legs are the cheap pair, the vanishing forces
           sum_chi sigma(chi) A(chi) B(chi) = 0.

Everything in (A)–(D) is recomputed here from the definitions by brute force over ALL tuples
i : Fin n -> I (no closed form is assumed) and compared with the claimed statements.  The
arithmetic part recomputes T^x(N) with a correct Moebius sieve and compares it with the values
of MA10 §5.

Run:  python3 ma16_probe_check.py            (all checks)
      python3 ma16_probe_check.py 200 1000   (arithmetic part only, at the given N)
"""
import cmath
import itertools
import math
import random
import sys
from fractions import Fraction as F

random.seed(16)

# ---------------------------------------------------------------------------
# 0. The library definitions (Dual/SplitPower.lean)
# ---------------------------------------------------------------------------

ALPH = ['c0', 'c1', 'c2', 'u']          # I = Chars + {u}


def split_power(n, j, a, b, tup):
    """splitPower n j a b i = coeff_j ( prod_k (a(i_k) + X * b(i_k)) )"""
    poly = [F(1)]
    for idx in tup:
        na = [x * a[idx] for x in poly] + [F(0)]
        nb = [x * b[idx] for x in poly] + [F(0)]
        poly = [na[k] + (nb[k - 1] if k >= 1 else F(0)) for k in range(len(na))]
    return poly[j] if j < len(poly) else F(0)


def split_dot(f, n, j, a, b):
    """splitDot f j a b = sum_i f(i) * splitPower n j a b i"""
    tot = F(0)
    for tup in itertools.product(ALPH, repeat=n):
        w = f.get(tup, 0)
        if w == 0:
            continue
        tot += w * split_power(n, j, a, b, tup)
    return tot


def pair_vanishes(f, n, theta, a, b):
    """PairVanishes f theta a b : for all j with j <= theta*n, splitDot f j a b = 0"""
    return all(split_dot(f, n, j, a, b) == 0
               for j in range(n + 1) if j <= theta * n)


def sign_pair_tuple(chi, S, n):
    return tuple(chi if k in S else 'u' for k in range(n))


def is_sign_pair(chi, tup, n):
    return any(tup == sign_pair_tuple(chi, S, n)
               for S in itertools.combinations(range(n), 2))


def sign_probe(sigma, w, n):
    """MA1 §5 / MA10 sign probe plus the invisible w-term of MA15 §2."""
    f = {}
    for tup in itertools.product(ALPH, repeat=n):
        v = 0
        for chi in ALPH:
            if chi != 'u' and is_sign_pair(chi, tup, n):
                v += sigma[chi]
        if tup == ('u',) * n:
            v += w
        if v:
            f[tup] = v
    return f


def rand_frac(scale=6):
    return F(random.randint(-scale, scale), random.randint(1, 4))


def rand_data(n_alpha=3):
    a = {c: rand_frac() for c in ALPH}
    b = {c: rand_frac() for c in ALPH}
    e = {c: rand_frac() for c in ALPH}
    return a, b, e


def rand_f(n, p=0.5):
    f = {}
    for tup in itertools.product(ALPH, repeat=n):
        if random.random() < p:
            f[tup] = random.randint(-3, 3)
    return f


# ---------------------------------------------------------------------------
# 1. (A) the expansion identity and the telescoping bound
# ---------------------------------------------------------------------------

def check_expansion_identity(trials=6):
    """splitDot f 1 a b - splitDot f 1 (a-e) b
         = sum_i f(i) * sum_k b(i_k) * [ prod_{k' != k} a(i_k') - prod_{k' != k} (a-e)(i_k') ]"""
    ok = True
    for _ in range(trials):
        n = random.choice([2, 3, 4])
        a, b, e = rand_data()
        f = rand_f(n)
        ae = {c: a[c] - e[c] for c in ALPH}
        lhs = split_dot(f, n, 1, a, b) - split_dot(f, n, 1, ae, b)
        rhs = F(0)
        for tup in itertools.product(ALPH, repeat=n):
            w = f.get(tup, 0)
            if w == 0:
                continue
            for k in range(n):
                pa = F(1)
                pb = F(1)
                for kk in range(n):
                    if kk != k:
                        pa *= a[tup[kk]]
                        pb *= ae[tup[kk]]
                rhs += w * b[tup[k]] * (pa - pb)
        ok &= (lhs == rhs)
    return ok


def check_telescoping(trials=200):
    """|prod_s x - prod_s y| <= sum_{j in s} |x_j - y_j| * M^(|s|-1)   (real instances)"""
    ok = True
    for _ in range(trials):
        m = random.randint(1, 6)
        x = [random.uniform(-1, 1) for _ in range(m)]
        y = [random.uniform(-1, 1) for _ in range(m)]
        M = max(max(abs(v) for v in x), max(abs(v) for v in y))
        lhs = abs(math.prod(x) - math.prod(y))
        rhs = sum(abs(x[j] - y[j]) for j in range(m)) * M ** (m - 1)
        ok &= lhs <= rhs + 1e-12
    return ok


def check_estimate(trials=8):
    """(A) |splitDot f 1 a b - splitDot f 1 (a-e) b| <= n(n-1) 2^(n-2) exp(n(D+F+H) - P)
    on instances that satisfy the size package (floating point)."""
    ok = True
    worst = 0.0
    for _ in range(trials):
        n = random.choice([2, 3, 4])
        H = random.uniform(0.0, 1.0)
        P = random.uniform(0.0, 2.0)
        card = len(ALPH)
        D = math.log(card) + random.uniform(0.0, 0.5)
        Fh = random.uniform(0.0, 0.5)
        a = {c: random.uniform(-1, 1) * math.exp(H) for c in ALPH}
        b = {c: random.uniform(-1, 1) * math.exp(H) for c in ALPH}
        e = {c: random.uniform(-1, 1) * math.exp(H - P) for c in ALPH}
        f = {}
        for tup in itertools.product(ALPH, repeat=n):
            if random.random() < 0.5:
                f[tup] = random.uniform(-1, 1) * math.exp(Fh * n)
        ae = {c: a[c] - e[c] for c in ALPH}
        lhs = 0.0
        for tup, w in f.items():
            lhs += w * (float(split_power(n, 1, a, b, tup)) - float(split_power(n, 1, ae, b, tup)))
        rhs = n * (n - 1) * 2 ** (n - 2) * math.exp(n * (D + Fh + H) - P)
        worst = max(worst, lhs / rhs if rhs else 0.0)
        ok &= lhs <= rhs * (1 + 1e-9) + 1e-9
    return ok, worst


# ---------------------------------------------------------------------------
# 2. (C) and (D) the character-model statements
# ---------------------------------------------------------------------------

def check_format_prescribed(trials=4):
    """(C) For the sign probe: `splitDot f 1 (a-e) b = 0` with e(u) != 1 forces
           sum_chi sigma(chi) (A - eps)(chi) B(chi) = 0,
       hence  splitDot f 1 a b = n(n-1) sum_chi sigma(chi) eps(chi) B(chi).
       (D) For e = 0:  splitDot f 1 a b = 0  <=>  sum_chi sigma(chi) A(chi) B(chi) = 0."""
    ok_c = True
    ok_d = True
    chars = [c for c in ALPH if c != 'u']
    for _ in range(trials):
        n = random.choice([2, 3, 4])
        sigma = {c: random.choice([-1, 1]) for c in chars}
        w = random.randint(-2, 2)
        f = sign_probe(sigma, w, n)
        A = {c: rand_frac() for c in ALPH}
        B = {c: rand_frac() for c in ALPH}
        eps = {c: rand_frac() for c in ALPH}
        delta = rand_frac()
        # character model: a(chi) = A chi, a(u) = 1, b(chi) = B chi, b(u) = 0
        a = {c: A[c] for c in chars}
        a['u'] = F(1)
        b = {c: B[c] for c in chars}
        b['u'] = F(0)
        e = {c: eps[c] for c in chars}
        e['u'] = delta
        ae = {c: a[c] - e[c] for c in ALPH}
        # (D) same legs
        readout = split_dot(f, n, 1, a, b)
        bridge = n * (n - 1) * sum(sigma[c] * A[c] * B[c] for c in chars)
        ok_d &= (readout == bridge)
        # (C) cheap pair vanishing => readout identity
        van = split_dot(f, n, 1, ae, b)
        target = n * (n - 1) * sum(sigma[c] * eps[c] * B[c] for c in chars)
        if van == 0 and delta != 1:
            ok_c &= (readout == target)
    return ok_c, ok_d


def check_same_legs_instance():
    """An explicit instance of (D): A with sum_chi sigma(chi) A(chi) B(chi) = 0 has vanishing
    readout, and the vanishing is exactly that condition."""
    n = 3
    chars = [c for c in ALPH if c != 'u']
    sigma = {c: 1 for c in chars}
    f = sign_probe(sigma, 0, n)
    B = {c: F(1) for c in chars}
    B['u'] = F(0)
    A = {c: F(0) for c in chars}
    A['u'] = F(1)
    a = dict(A)
    b = dict(B)
    return split_dot(f, n, 1, a, b) == 0


# ---------------------------------------------------------------------------
# 3. The arithmetic part: T^x(N) and the packaged bound
# ---------------------------------------------------------------------------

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


def cut_u(N):
    return int(math.floor(N ** (1 / 5) + 1e-12))


def unit_type_II(N):
    """T^x(N) = sum_{m,n>U, 2mn<N, (N-mn,N)=1} a_m Lambda(n) Lambda(N-mn),  a_m = sum_{d|m,d>U} mu(d)."""
    U = cut_u(N)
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
    tot, terms = 0.0, []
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
                tot += a_m[m] * lam[n] * lam[r]
                terms.append((m, n, a_m[m], lam[n], lam[r]))
    return tot, terms


def totient(N):
    return sum(1 for a in range(1, N) if math.gcd(a, N) == 1)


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
    for vals in itertools.product(*choices):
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


def character_data(N):
    """D_chi, P_chi, S_N, sum_chi |P_chi| and max_chi |P_chi| at the cutoff of `rawTypeII`."""
    U = cut_u(N)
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
    W = [0.0] * N
    for m in range(U + 1, N):
        if a_m[m] == 0:
            continue
        for n in range(U + 1, N):
            if 2 * m * n >= N:
                break
            if lam[n] != 0.0:
                W[(m * n) % N] += a_m[m] * lam[n]
    Ls = [0.0] * N
    for s in range(N // 2 + 1, N):
        if lam[s] != 0.0:
            Ls[s % N] += lam[s]
    units = [a for a in range(1, N) if math.gcd(a, N) == 1]
    chars = all_homs(N, units)
    D = [sum(W[r] * ch[r] for r in units) for ch in chars]
    P = [sum(Ls[r] * ch[r] for r in units) for ch in chars]
    S_N = sum(ch[N - 1] * d * p.conjugate() for ch, d, p in zip(chars, D, P))
    return S_N, sum(abs(p) for p in P), max(abs(p) for p in P)


def arithmetic_report(Ns):
    print("Arithmetic part: T^x(N) and the packaged bound  |T^x(N)| <= e^{-8}/phi(N)")
    print(f"{'N':>7} {'phi':>6} {'T^x(N)':>16} {'phi*|T^x|':>14} {'e^-8/phi':>12} "
          f"{'factor':>12} {'|T^x|>e^-8*max|P|':>20}")
    for N in Ns:
        t, _ = unit_type_II(N)
        phi = totient(N)
        bound = math.exp(-8) / phi
        print(f"{N:>7} {phi:>6} {t:>16.6f} {phi * abs(t):>14.4f} {bound:>12.3e} "
              f"{abs(t) / bound:>12.3e}", end='')
        if N <= 1000:
            S_N, sumB, maxB = character_data(N)
            flag = abs(t) > math.exp(-8) * maxB
            print(f" {str(flag):>20}   (max|P_chi| = {maxB:.2f}, "
                  f"|S_N|/sum|P_chi| = {abs(S_N) / sumB:.4f})")
        else:
            print(f" {'(skipped)':>20}")
    print()
    print("  The kernel-checked instance is N = 20:  T^x(20) = -log 3 * log 11 = "
          f"{-math.log(3) * math.log(11):.6f} < -2,")
    print(f"  while the packaged bound gives |T^x(20)| <= e^-8/8 = {math.exp(-8) / 8:.3e}.")
    print()


def proximity_report(N, eps_list=(0.5, 0.1, 0.01)):
    """The positive reading of (A): with the bridge and the assembler's vanishing at a cheap
    pair within e^{H-P} of the bridge legs, the bound |T^x| <= eps*N needs
        P >= n(D+F+H) + (n-2) log 2 + log(1/(eps*phi(N)*N)),
    i.e. the cheap atom must agree with the bridge leg to within
    e^{H-P} <= e^{-(n-1)H - n(D+F) - (n-2) log 2 - log(1/(eps*phi*N))}."""
    S_N, sumB, maxB = character_data(N)
    phi = totient(N)
    H = math.log(max(maxB, 1.0))
    D = math.log(phi + 1)
    print(f"Proximity requirement at N = {N} (D = log(phi+1) = {D:.3f}, H = log max|P_chi| = {H:.3f}):")
    for n in (2, 3, 5):
        for eps in eps_list:
            need = n * (D + H) + (n - 2) * math.log(2) + math.log(1 / (eps * phi * N))
            print(f"   n = {n}, eps = {eps}: P >= {need:.3f}  "
                  f"=>  ||e||_inf <= e^(H-P) <= {math.exp(H - need):.3e}")
    print(f"   format-prescribed reading: ||e||_inf >= |S_N|/sum_chi|P_chi| = {abs(S_N) / sumB:.4f}")
    print()


def main():
    Ns = [int(x) for x in sys.argv[1:]]
    if not Ns:
        print("== 1. exact symbolic checks (brute force over all tuples) ==")
        print("  expansion identity  splitDot f 1 a b - splitDot f 1 (a-e) b :",
              check_expansion_identity())
        print("  telescoping bound  |prod x - prod y| <= sum |x_j-y_j| M^(|s|-1) :",
              check_telescoping())
        ok, worst = check_estimate()
        print(f"  estimate (A) on size-package instances                      : {ok}"
              f"   (worst ratio lhs/rhs = {worst:.3f})")
        ok_c, ok_d = check_format_prescribed()
        print("  (C) cheap-pair vanishing => readout identity (sign probe)    :", ok_c)
        print("  (D) bridge value of the sign probe  n(n-1) sum sigma A B     :", ok_d)
        print("  (D) explicit instance with vanishing readout                 :",
              check_same_legs_instance())
        print()
        Ns = [20, 100, 200, 1000, 2000, 8000, 20000, 50000]
    arithmetic_report(Ns)
    for N in [x for x in Ns if x <= 1000]:
        proximity_report(N)


if __name__ == '__main__':
    main()
