"""Numerical/exact check of the MA14 §5 (L4) construction on the ACTUAL Goldbach
incidence matrix M of MA3 §1.

Perturbation (Branch 2):  e(q) = alpha_q = q^(1/r)-1,  e(p) = 1,  e(1) = delta = 0.
Claimed: for every scalar t,
    J_0(t) = splitDot f 0 (a-e) (b+t e) = 0
    J_1(t) = splitDot f 1 (a-e) (b+t e) = 0          (exact, termwise)
so PairVanishes f theta' (a-e) (b+t e) holds for every theta' with 1 <= theta' n < 2,
while J_2(t) = C U^(n-2) t (A_r + t A_0) != 0 when A_r != 0  (R >= 2 impossible, MA7).

Also checks the literal L2 size package  ||e_i|| <= exp(H-P)  with P > 0
(house reading:  H = log(N^(1/r)+1),  house(e_q) <= q^(1/r)+1).
"""
import os
import sys
from math import log
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:                                    # MA14.1's incidence construction, copied next to this file
    from incidence import incidence
except ImportError:                     # fall back to the original scratch location
    sys.path.insert(0, '/tmp/opencode/ma14l2')
    from incidence import incidence

t = sp.Symbol('t')
n = 5
C = n * (n - 1)
delta = sp.Integer(0)
U = 1 - delta

for N in [200, 1000, 2000]:
    Ucut, M = incidence(N)
    Q = sorted({q for (q, p) in M})
    P = sorted({p for (q, p) in M})
    r = 2
    alpha = {q: sp.sqrt(sp.Integer(q)) - 1 for q in Q}
    beta = {p: sp.sqrt(sp.Integer(p)) - 1 for p in P}
    # a - e and b + t e on the three index classes
    ame = {'q': lambda q: alpha[q] - alpha[q], 'p': lambda p: sp.Integer(1) - 1, '1': lambda _: U}
    bte = {'q': lambda q: 0 + t * alpha[q], 'p': lambda p: beta[p] + t * 1, '1': lambda _: 0 + t * delta}

    def per_tuple(q, p, j):
        """coeff of X^j in the tuple polynomial (exact)."""
        X = sp.Symbol('X')
        poly = (ame['q'](q) + X * bte['q'](q)) * (ame['p'](p) + X * bte['p'](p)) \
            * (ame['1'](None) + X * bte['1'](None)) ** (n - 2)
        return sp.Poly(sp.expand(poly), X).coeff_monomial(X ** j)

    J = [sp.expand(C * sum(v * per_tuple(q, p, j) for (q, p), v in M.items())) for j in range(3)]
    A_r = sp.expand(sum(v * alpha[q] * beta[p] for (q, p), v in M.items()))
    A_0 = sp.expand(sum(v * alpha[q] for (q, p), v in M.items()))
    J2_claim = sp.expand(C * U ** (n - 2) * t * (A_r + t * A_0))

    # house reading of the literal L2 size package
    H = log(N ** (1.0 / r) + 1)
    house_e_max = max(q ** (1.0 / r) + 1 for q in Q)     # >= house(alpha_q)
    P_max = H - log(house_e_max)

    print(f"N={N}  r={r}  n={n}  |Q|={len(Q)}  |P|={len(P)}  U_cut={Ucut}")
    print(f"   J_0(t) = {J[0]}    J_1(t) = {J[1]}   (exact)")
    print(f"   J_2(t) == C*U^(n-2)*t*(A_r + t*A_0): {sp.expand(J[2] - J2_claim) == 0}")
    print(f"   A_r = {sp.N(A_r, 12)}   A_0 = {sp.N(A_0, 12)}   A_r != 0: {A_r != 0}")
    print(f"   H = log(N^(1/r)+1) = {H:.4f}   max_q(q^(1/r)+1) = {house_e_max:.4f}"
          f"   =>  P <= {P_max:.4f} > 0 : {P_max > 0}")
    print()
