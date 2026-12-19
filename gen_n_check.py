import sympy as sp
X = sp.Symbol('X')
alpha, beta, eps, eta, delta, t, n = sp.symbols('alpha beta eps eta delta t n')
U = 1 - delta
W0 = U ** (n - 2)
W1 = (n - 2) * U ** (n - 3) * t * delta
W2 = sp.binomial(n - 2, 2) * U ** (n - 4) * t ** 2 * delta ** 2
prod = sp.Poly(sp.expand(((alpha - eps) + X * t * eps) * ((1 - eta) + X * (beta + t * eta))
                         * (W0 + X * W1 + X ** 2 * W2)), X)
j0 = prod.coeff_monomial(X ** 0)
j1 = prod.coeff_monomial(X ** 1)
j2 = prod.coeff_monomial(X ** 2)

j0_claim = U ** (n - 2) * (alpha - eps) * (1 - eta)
j1_claim = (U ** (n - 2) * (alpha - eps) * beta
            + t * U ** (n - 3) * (U * (eps * (1 - eta) + (alpha - eps) * eta)
                                  + (n - 2) * delta * (alpha - eps) * (1 - eta)))
for nn in [2, 3, 4, 5, 6, 9]:
    s = {n: nn}
    print(f"n={nn}: J0 ok: {sp.expand((j0 - j0_claim).subs(s)) == 0}   "
          f"J1 ok: {sp.expand((j1 - j1_claim).subs(s)) == 0}   "
          f"degenerate J0={sp.expand(j0.subs({eps: alpha, eta: 1}))}, "
          f"J1={sp.expand(j1.subs({eps: alpha, eta: 1}))}, "
          f"J2={sp.factor(j2.subs({eps: alpha, eta: 1}).subs(s))}")
print()
print("general-n J1 identity, factored difference:")
print("   ", sp.factor(sp.simplify(j1 / U ** (n - 3) - j1_claim / U ** (n - 3))))
