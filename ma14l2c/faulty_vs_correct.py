"""Effect of the repository incidence.py Möbius bug on the MA14.3 §4 table."""
import os
import sys

import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))  # repository root: the faulty incidence.py
sys.path.insert(0, HERE)                   # corrected incidence_correct.py
import incidence as faulty
import incidence_correct as good

# the bug, isolated
mu = faulty.moebius(50)
print('faulty mu(6) =', mu[6], ' correct mu(6) =', sp.mobius(6))
bad = [k for k in range(1, 51) if mu[k] != sp.mobius(k)]
print('faulty mu wrong for', len(bad), 'of 1..50, first few:', bad[:10])

for N in (200, 1000, 2000):
    Uf, Mf = faulty.incidence(N)
    Ug, Mg, _, _ = good.incidence(N)
    assert Uf == Ug
    def stats(M):
        Q = sorted({q for q, p in M})
        P = sorted({p for q, p in M})
        rows = {q: sum(M.get((q, p), 0) for p in P) for q in Q}
        al = {q: q ** 0.5 - 1 for q in Q}
        be = {p: p ** 0.5 - 1 for p in P}
        Ar = sum(M.get((q, p), 0) * al[q] * be[p] for q in Q for p in P)
        A0 = sum(rows[q] * al[q] for q in Q)
        S = sum(abs(v) for v in M.values())
        return len(Q), len(P), S, Ar, A0, sorted(rows.items())
    f, g = stats(Mf), stats(Mg)
    print('\nN =', N)
    print('  faulty   |Q|,|P|,S_M,A_r,A0 =', f[:5])
    print('  correct  |Q|,|P|,S_M,A_r,A0 =', g[:5])
    print('  faulty rows :', f[5])
    print('  correct rows:', g[5])
