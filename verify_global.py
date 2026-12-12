"""Exact algebra checks for two-cycles.tex.  Requires only SymPy.

They verify polynomial and rational identities, including the finite
positivity certificate.  The analytic estimates and compactness arguments
are proved separately in the manuscript.
"""
import sympy as sp


checks = []


def identity(name, difference):
    if sp.cancel(difference) != 0:
        raise ArithmeticError(f"{name}: {sp.factor(difference)}")
    checks.append(name)


def geometry_and_flux():
    x, y, a, b, c, d, e, w, sigma = sp.symbols("x y a b c d e w sigma")
    A, E, D, h = sp.symbols("A E D h")
    power = w / (2 + w)
    for side in (1, -1):
        # Pull back by reflection before taking the divergence.
        def field(x):
            return (d*(sigma-y**2) + x*(a+(2+w)*y),
                    sigma-y**2 + b*x + c*x**2 + e*x*y)

        P, Q = field(side*x)
        P *= side
        weighted = sp.diff(P, x) + sp.diff(Q, y) - power*P/x
        target = (1-power)*a + side*e*x - (sigma-y**2)*side*d*power/x
        identity(f"weighted divergence, side {side}", weighted-target)
        G = A + side*E*x - side*D*(sigma-y**2)/(2*x)
        g = A + b*D/6 + side*(E+c*D/6)*x - side*sigma*D/(3*x)
        Y2 = sigma + side*b*x/2 + c*x**2/3 + h/x
        # After vertical integration, divide the difference by 2*Y.
        # It equals -(sD/6) (Y^2)', so that the full difference is
        # -(2sD/9) (Y^3)' and integrates to zero between turning points.
        vertical_mean = (G-g).expand().subs(y**2, Y2/3)
        identity(f"area reduction, side {side}",
                 vertical_mean + side*D*sp.diff(Y2, x)/6)
        saddle = {y: 0, sigma: -side*b*x - c*x**2}
        identity(f"saddle trace, side {side}", (G-g).subs(saddle))
    H3 = x*y**2 - c*x**3/3
    P2, Q2 = sp.diff(H3, y), -sp.diff(H3, x)
    identity("radial part", x*P2+y*Q2-(-y*sp.diff(H3, x)+x*sp.diff(H3, y)))
    identity("angular part", -y*P2+x*Q2+3*H3)
    lam = sp.Symbol("lambda")
    identity("normal potential edge",
             4-27*lam**2*(1-lam)-(3*lam+1)*(3*lam-2)**2)
    matrix = sp.Matrix([A+b*D/6, E+c*D/6, -sigma*D/3]).jacobian((A, E, D))
    identity("nonzero direction", matrix.det()+sigma/3)


def center_coefficients():
    lam = sp.Symbol("lambda")
    half = sp.Rational(1, 2)

    def coefficient(i, n):
        return sum(sp.binomial(i-half, 2*n-j)*sp.binomial(-n-half, j)*lam**j
                   for j in range(2*n+1))

    rows = sp.Matrix([[coefficient(i, n) for i in (0, 1, -1)] for n in range(3)])
    identity("center X derivative", rows[1, 1]-rows[1, 0]+(1+3*lam)/2)
    identity("center Y derivative", rows[1, 2]-rows[1, 0]-3*(1+lam)/2)
    identity("center determinant", rows.det()+5*(1+3*lam)**2/8)
    n = sp.Symbol("n", integer=True, nonnegative=True)
    # Compare beta integrals for an arbitrary coefficient of lambda^j
    # with the product of the two binomial expansions.
    j = sp.Symbol("j", integer=True, nonnegative=True)
    rising = sp.rf
    k = 2*n-j
    # Direct coefficient of lambda^j in [t^(2n)].
    direct = (rising(half, k)/sp.factorial(k)
              * rising(n+half, j)/sp.factorial(j))
    # In the normalized beta average the two exponents are k and j.
    averaged = (sp.binomial(3*n, n)*sp.binomial(2*n, j)
                * rising(half, k)*rising(n+half, j)/rising(n+1, 2*n))
    identity("all beta coefficients", sp.combsimp(direct/averaged)-1)
    factor = sp.binomial(3*n, n)*4**n/sp.binomial(2*n, n)
    ratio = sp.combsimp(factor.subs(n, n+1)/factor)
    expected = (sp.Rational(27, 4)*(n+sp.Rational(1, 3))*
                (n+sp.Rational(2, 3))/(n+half)**2)
    identity("beta prefactor", ratio-expected)
    identity("monotone ratio", ratio-sp.Rational(27, 4)*(1-1/(36*(n+half)**2)))


def curvature():
    lam, r, m, p, z, k, j = sp.symbols("lambda r m p z k j")
    U = lambda x: (x-1)**2*(1+lam*(x-1))
    V = lambda x: 2*(x-1)+3*lam*(x-1)**2
    relation = 2*(m-1)+lam*(3*(m-1)**2+r**2)
    B = 1 + 3*lam*(m-1)
    identity("equal levels", U(m+r)-U(m-r)-2*r*relation)
    identity("left derivative", V(m-r)+2*r*(B-lam*r)-relation)
    identity("right derivative", V(m+r)-2*r*(B+lam*r)-relation)
    identity("B squared", B**2-1+3*lam**2*r**2-3*lam*relation)
    # Common factor in D_i cancels in both ratios.
    def density(i):
        return p**i*((1-z)**(2*i-1)/(1-k)+(1+z)**(2*i-1)/(1+k))

    X = sp.factor(density(1)/density(0))
    Y = sp.factor(density(-1)/density(0))
    identity("turning X", X-p*(1-z**2)*(1-k*z)/(1+k*z))
    identity("turning Y", Y-(1+3*z**2+k*z*(3+z**2))/(p*(1-z**2)**2*(1+k*z)))
    # Solve the differential constraints r=2pz, m=p(1+z^2)
    # with dot r=r and dot m=-kr, independently of the printed formulas.
    pdot, zdot = sp.symbols("pdot zdot")
    constraints = (pdot*z+p*zdot-p*z,
                   pdot*(1+z**2)+2*p*z*zdot+2*k*p*z)
    sol = sp.solve(constraints, (pdot, zdot))
    identity("dot z", sol[zdot]-z*(1+z**2+2*k*z)/(1-z**2))
    identity("dot p", sol[pdot]+2*p*z*(z+k)/(1-z**2))
    k_expr = lam*r/sp.sqrt(1-3*lam**2*r**2)
    identity("dot k", r*k_expr.diff(r)-k_expr*(1+3*k_expr**2))

    def dot(expr):
        return sp.factor(expr.diff(z)*sol[zdot] + expr.diff(p)*sol[pdot]
                         + expr.diff(k)*k*(1+3*k**2))

    dx, dy = dot(X), dot(Y)
    N = 3*k+2*z-k*z**2
    identity("first derivative factorization",
             dx+2*p*z*N*(1+k**2-2*k**2*z**2)/((1-z**2)*(1+k*z)**2))
    k_from_j = 2*j/(1-3*j**2)
    lam_from_j = j*(1+z**2+2*j*z)/(z*(1+3*j**2))
    identity("N and j", N.subs(k, k_from_j)-2*(3*j+z)*(1-j*z)/(1-3*j**2))
    identity("lambda and j", 1+3*lam_from_j-(z+3*j)*(1+3*j*z)/(z*(1+3*j**2)))
    numerator = sp.factor(dx*dot(dy)-dy*dot(dx))
    P = (5+7*z**2+(14*z+10*z**3)*k+(6+12*z**2-18*z**4)*k**2
         +(18*z-10*z**3-32*z**5)*k**3+(-3+21*z**2-22*z**4-8*z**6)*k**4)
    identity("curvature factorization",
             numerator + 32*z**4*N**2*P/((1-z**2)**7*(1+k*z)**3))
    a, b = sp.symbols("a b")
    transformed = sp.Poly(sp.cancel((1+a)**6*(1+b)**4*
                          P.subs({z: a/(1+a), k: (b-1)/(b+1)})), a, b)
    rows = [[8, 32, 0, 32, 8], [16, 200, 0, 184, 80],
            [0, 464, 144, 384, 320], [0, 456, 576, 376, 640],
            [0, 192, 768, 272, 640], [0, 0, 384, 288, 256],
            [0, 0, 0, 192, 0]]
    polynomial = sum(c*a**i*b**j for i, row in enumerate(rows)
                     for j, c in enumerate(row))
    identity("entire table", transformed.as_expr()-polynomial)
    if min(transformed.coeffs()) <= 0 or transformed.coeff_monomial(1) <= 0:
        raise ArithmeticError("positivity certificate")
    print("Positivity certificate: exact 7 by 5 table, no terms outside the table.")


def determinant_identities():
    # Formal expectation symbols. Columns stand for E[C], E[v C],
    # E[v C'] transposed, with C=(1,X,Y).
    x, y, v, vx, vy, dx, dy, u = sp.symbols("X Y v vX vY dX dY u")
    m = sp.Matrix([[1, x, y], [v, vx, vy], [0, dx, dy]])
    identity("covariance sign", m.det()-((vx-v*x)*dy-(vy-v*y)*dx))
    transform = sp.Matrix([[u, -1, 0], [sp.S.Half, 0, 0], [0, 0, 1/(2*u)]])
    identity("area determinant prefactor", transform.det()-1/(4*u))
    # Evaluate the opposite centroid after eliminating E at the first one.
    A, E, m1, m2 = sp.symbols("A E m1 m2")
    identity("opposite edge sign", (A+E*m2).subs(E, -A/m1)-A*(1-m2/m1))


if __name__ == "__main__":
    geometry_and_flux()
    center_coefficients()
    curvature()
    determinant_identities()
    print(f"Verified {len(checks)} exact identities.")

