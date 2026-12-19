"""Exact checks for the readout-based MA14 L2c budget comparison."""
import sympy as sp

n, D, F, H, lam, logS, T, logC = sp.symbols(
    'n D F H lambda logS T logC', real=True
)
X = D + F + 4 + H
B = n * X - lam * (2 * H + logS - T)
expected = ((n - 2 * lam) * H + n * (D + F + 4)
            - lam * logS - (1 - lam) * T - logC)
assert sp.expand(B - T - logC - expected) == 0

# After logS <= logN + kappa and T <= logN + c, the possibly
# lambda-dependent logN terms cancel exactly.
logN, kappa, c = sp.symbols('logN kappa c', real=True)
weakened = (B - T - logC).subs({logS: logN + kappa, T: logN + c})
weakened_expected = ((n - 2 * lam) * H + n * (D + F + 4)
                     - logN - lam * kappa - (1 - lam) * c - logC)
assert sp.expand(weakened - weakened_expected) == 0

# Check the numerical direction in a representative scoped parameter set.
vals = {n: 5, D: 6.5, F: 0, H: 4.0, lam: 0.1,
        logS: 10.0, T: sp.log(2000) - 2 * sp.log(2), logC: sp.log(20)}
print('B-(T+log C) at representative values =',
      sp.N((B - T - logC).subs(vals), 12))
print('All exact budget identities passed.')
