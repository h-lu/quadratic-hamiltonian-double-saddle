"""Pairs of limit cycles near quadratic Hamiltonian two-saddle loops.

Reproduction source. Extract the text attachment of the paper and run
    python3 two-saddle-checks.txt
To run a single part, append algebra, returns or integrals to that command.
Reference environment: Python 3.14.4, SymPy 1.14.0, python-flint 0.9.0.
All data are included here. There are no file, network or plotting inputs.

Algebra: the finite checks for the normal form, moments and constructions,
then enumeration conditional on the analytic restrictions in the paper.
Returns: two passes through each interval Taylor enclosure and five root
brackets evaluated both by quadrature and by complete elliptic integrals.
Integrals: independent precisions and subdivisions for the weighted trials.
Appendix C derives the deterministic bounds used in the enclosures.
The neighborhood and asymptotic results have analytic proofs in the paper.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb
import sys

import sympy as sp
import flint
from flint import arb, acb, ctx


def require(test, message):
    if not test:
        raise ArithmeticError(message)


# Exact identities and enumeration

checked = []


def identity(name, difference):
    value = sp.cancel(sp.expand(difference))
    if value != 0:
        raise ArithmeticError(f"{name}: {sp.factor(value)}")
    checked.append(name)


def reduction():
    x, y, b, c, rho, shear = sp.symbols("x y b c rho shear")
    d, alpha, beta, k = sp.symbols("d alpha beta k")
    q, z, delta = sp.symbols("q z delta", positive=True)
    v = sp.Symbol("v")
    normalized = x * (y**2-rho-b*x/2-c*x**2/3)
    P, Hpart = sp.diff(normalized, y), -sp.diff(normalized, x)
    identity("base P", P-2*x*y)
    identity("base Q", Hpart-(rho-y**2+b*x+c*x**2))
    sheared = sp.expand((P+shear*Hpart).subs(x, x-shear*y))
    identity("shear coefficient", sheared.coeff(y, 2) - (-3*shear+c*shear**3))

    # Regard z and q as symbols connected by dq/dz=k q/z.
    P = k * (x*y+d)
    Q = rho+b*x+c*x*x+(alpha+beta*x)*y-y*y
    Y = sp.Symbol("Y")
    for side in (1, -1):
        D, A, B = side*delta**3*d, delta*alpha, side*beta/delta
        C = (2-k)*D
        R, sigma = rho-beta*d, delta**2
        poly_chart = {x: side*q/sigma, y: Y/delta}
        poly_q = k*(q*Y+D)
        poly_Y = sigma*rho+side*b*q+c*q**2/sigma+(A+B*q)*Y-Y**2
        identity(f"polynomial chart q, side {side}",
                 side*delta**3*P.subs(poly_chart)-poly_q)
        identity(f"polynomial chart Y, side {side}",
                 sigma*Q.subs(poly_chart)-poly_Y)
        # log of the Jacobian of (q,Y) -> (z,v) has derivative
        # (2/k-1) q'/q, since the Jacobian is q**(2/k-1)/k.
        identity(f"independent divergence check, side {side}",
                 poly_q.diff(q)+poly_Y.diff(Y)+(2/k-1)*poly_q/q-(A+B*q+C/q))
        substitution = {x: side*q/sigma, y: (v/z-D/q)/delta}
        qdot = sp.cancel((side*delta**3*P).subs(substitution))
        zdot = sp.cancel(z*qdot/(k*q))
        identity(f"z derivative, side {side}", zdot-v)
        vdot = zdot*v/z+z*(sigma*Q.subs(substitution)-D*qdot/q**2)
        force = z*(sigma*R+side*b*q+c*q*q/sigma-A*D/q-D**2/q**2)
        damping = A+B*q+C/q
        identity(f"transformed field, side {side}", vdot-force-v*damping)
        identity(f"common signed damping, side {side}",
                 damping.subs(q, side*sigma*x)-delta*(alpha+beta*x+(2-k)*d/x))
        identity(f"root product sign, side {side}", B*C-sigma*beta*(2-k)*d)
        dz = sp.diff(force, z) + sp.diff(force, q)*k*q/z
        desired = (sigma*R+(k+1)*side*b*q+(2*k+1)*c*q*q/sigma
                   +(k-1)*A*D/q+(2*k-1)*D**2/q**2)
        identity(f"force derivative, side {side}", dz-desired)
        for sign in (1, -1):
            absd, u = sp.symbols("absd u", positive=True)
            small_eqn = sp.cancel(q**2*force/(z*D**2))
            small_eqn = small_eqn.subs({q: sigma*absd*u, d: sign*absd})
            target = (R.subs(d, sign*absd)*u**2+side*b*absd*u**3
                      +c*absd**2*u**4-side*sign*alpha*u-1)
            identity(f"small roots, side {side}, sign d {sign}", small_eqn-target)

    lam = sp.Symbol("lambda")
    U = (x-1)**2*(1+lam*(x-1))
    edge_quotient = sp.cancel((U-U.subs(x, 0))/x)
    identity("boundary discriminant",
             sp.discriminant(edge_quotient, x)-(1+3*lam)*(1-lam))
    identity("simultaneous endpoints",
             U.subs({lam: -sp.S.One/3, x: 3})-U.subs({lam: -sp.S.One/3, x: 0}))


def passage():
    # The factors involving omega_m are frozen when taking the derivative.
    r, power, M, sigma = sp.symbols("r r_power M sigma", positive=True)
    k, b, c, R, A, B, C, D = sp.symbols("k b c R A B C D")
    q = M*power  # M=m**k, power=r**k
    f = r*(sigma*R+b*q+c*q**2-A*D/q-D**2/q**2)
    g = A+B*q+C/q
    identity("rescaled logarithmic force derivative",
             k*M*f.diff(M)-k*r*(b*q+2*c*q**2+A*D/q+2*D**2/q**2))
    identity("rescaled logarithmic damping derivative",
             k*M*g.diff(M)-k*(B*q-C/q))
    lam, t = sp.symbols("lam t")
    f0 = lam*(r-t**4/r**3)+2*(1-lam)*r**3
    f1 = 4*lam*t**4/r**3+4*(1-lam)*r**3
    W2 = lam*(r**2-1)*(1-t**4/r**2)+(1-lam)*(r**4-1)
    ell_numerator = 2*lam*t**4*(1-r**-2)+(1-lam)*(r**4-1)
    identity("W squared as primitive", W2.diff(r)-2*f0)
    identity("W starts at zero", W2.subs(r, 1))
    identity("time derivative numerator", ell_numerator.diff(r)-f1)
    identity("time derivative initial condition", ell_numerator.subs(r, 1))
    identity("upper bound when t=0",
             (W2-ell_numerator).subs(t, 0)-lam*(r**2-1))
    # W=w/x, s=log(x/eps), Y=W^2/2 in the simple-saddle calculation.
    x, w, f, b = sp.symbols("x w f b")
    dY_ds = x*(f+b*w)/x**2-2*(w**2/2)/x**2
    identity("log-distance equation", dY_ds-(f/x+b*w/x-2*(w/x)**2/2))
    L, T0, T1, Ti = sp.symbols("L T0 T1 Tminus")
    P, H, J = L*Ti, T0-L*Ti, T1-L**2*Ti
    identity("subtraction at the saddle",
             (A+B*L+C/L)*P+A*H+B*J-(A*T0+B*T1+C*Ti))
    # Zero criterion for derivative of the matching difference.
    Ep, Em, outer, fm = sp.symbols("Ep Em outer fm", nonzero=True)
    identity("equal-slope criterion",
             outer*(-fm*Ep)+fm/Em-(-fm/Em)*(outer*Ep*Em-1))


def examples():
    delta, q, x = sp.symbols("delta q x", positive=True)
    d, k, c = delta, 2+delta, -delta**2
    # The distant side uses s=-1, delta=sqrt(-c).
    D = -delta**3*d
    alpha, beta = delta**4*(delta-sp.Rational(5, 2)), -delta**6
    A, B, C = delta*alpha, -beta/delta, (2-k)*D
    U = delta**2*(1-beta*d)+2*q+c*q**2/delta**2-A*D/q-D**2/q**2
    expected = delta-sp.Rational(5, 2)+q+1/q
    identity("escaping example damping", (A+B*q+C/q)/delta**5-expected)
    identity("escaping example restoring force", U.subs(delta, 0)-(2*q-q**2))
    identity("escaping force has no first order correction", U.diff(delta).subs(delta, 0))
    identity("limiting determinant at distant center", (-k*q*U.diff(q)).subs({q: 2, delta: 0})-8)
    identity("trace through order six",
             ((A+B*q+C/q)/delta**5).subs(q, 2)-delta)
    Y = sp.Symbol("Y")
    poly_x = k*(q*Y+D)
    poly_y = delta**2+2*q-q*q+(A+B*q)*Y-Y**2
    identity("certificate q coefficient", poly_x-k*(q*Y-delta**4))
    identity("certificate Y coefficient",
             poly_y-(delta**2+2*q-q**2+delta**5*(delta-sp.Rational(5, 2)+q)*Y-Y**2))
    identity("certificate divergence",
             poly_x.diff(q)+poly_y.diff(Y)-delta*Y-delta**5*(delta-sp.Rational(5, 2)+q))
    potential = -q**2+q**3/3
    identity("distant potential", potential.subs(q, 2*x)-potential.subs(q, 2)
             -4*(x-1)**2*(1+sp.Rational(2, 3)*(x-1)))
    identity("center energy", potential.subs(q, 2)+sp.Rational(4, 3))

    # Compute the derivatives by an independent inverse series at q=2.
    # V(2+u)-V(2)=u^2+u^3/3. Solve it as t^2 up to order four.
    t, j, h = sp.symbols("t j h")
    u = t+j*t**2+h*t**3
    equation = sp.expand(u**2+u**3/3-t**2)
    solve = sp.solve([equation.coeff(t, i) for i in (3, 4)], (j, h), dict=True)[0]
    local = 2+u.subs(solve)
    def coefficient(i):
        expr = local.diff(t)*local**(i-sp.S.Half)
        return [sp.simplify(expr.diff(t, n).subs(t, 0)/sp.factorial(n)) for n in (0, 2)]
    def derivative(i):
        a0, a2 = coefficient(i)
        b0, b2 = coefficient(0)
        # integral t^2 sqrt(1-t^2) / integral sqrt(1-t^2) = 1/4
        return sp.simplify((a2*b0-a0*b2)/(4*b0**2))
    identity("center average of q", derivative(1)+sp.Rational(3, 16))
    identity("center average of inverse q", derivative(-1)-sp.Rational(5, 64))
    identity("center crossing", derivative(1)+derivative(-1)+sp.Rational(7, 64))
    # Boundary density sqrt(q(1-q/3)) on [0,3].
    def boundary(i):
        return (sp.Integer(3)**i * sp.gamma(i+sp.Rational(3, 2))
                * sp.gamma(3)/(sp.gamma(sp.Rational(3, 2))*sp.gamma(i+3)))
    identity("outer average of q", boundary(1)-sp.Rational(3, 2))
    identity("outer average of inverse q", boundary(-1)-sp.Rational(4, 3))
    identity("outer value of M", boundary(1)+boundary(-1)-sp.Rational(5, 2)-sp.Rational(1, 3))
    a, b = 3*delta**2, 12*delta**4/7
    right = a+b*q+(2-k)*d/q
    left = delta*a-b/delta*q+(2-k)*D/q
    identity("mixed example, right", sp.cancel(right/delta**2).subs(delta, 0)-(3-1/q))
    identity("mixed example, left", sp.cancel(left/delta**3).subs(delta, 0)-(3-12*q/7))
    unscaled = -x-x**2+delta**2*x**3/3
    scaled = -delta**2*q-q**2+q**3/3
    identity("partial escape potential", delta**4*unscaled.subs(x, q/delta**2)-scaled)
    identity("partial escape derivative", -scaled.diff(q)-delta**2-q*(2-q))
    identity("nonzero limiting right derivative", scaled.diff(q).subs({delta: 0, q: 3})-3)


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


def variations():
    k, z, q, A, B, C, D, sigma, a, b, rho = sp.symbols(
        "k z q A B C D sigma a b rho")
    w0, w1, direction, h0, h1 = sp.symbols("w0 w1 direction h0 h1")
    U = sigma*rho + a*q + b*q**2 - D*(A/q+B) - D**2/q**2
    F = z*U
    G = A+B*q+C/q
    W = w0+w1*q
    h = h0+h1*q
    Z = z*h/(k*q)

    def dz(expr):
        return expr.diff(z)+(k*q/z)*expr.diff(q)

    def moved_density(expr):
        change = {A: A+direction*w0, B: B+direction*w1,
                  z: z+direction*Z, q: q+direction*h}
        moved = expr.subs(change, simultaneous=True) * (1+direction*dz(Z))
        return moved.diff(direction).subs(direction, 0)

    identity("q velocity of the moving coordinate", Z*dz(q)-h)
    identity("force density variation", moved_density(F)+z*D*W/q-dz(Z*F))
    identity("damping density variation", moved_density(G)-W-dz(Z*G))
    identity("partial U derivative", U.diff(A)*w0+U.diff(B)*w1+D*W/q)
    L = sp.Symbol("L")
    identity("vanishing saddle trace factorization",
             (G/B).subs(A, -B*L-C/L)-(q-L)*(1-C/(B*L*q)))

    t, P, l1, p1 = sp.symbols("t P l1 p1")
    Q = (1-t)*P+t*L
    dotQ = (1-t)*p1+t*l1
    identity("fixed position variation",
             l1+(Q-L)*(p1-l1)/(P-L)-dotQ)
    identity("log derivative of dm/dt",
             (p1-l1)/(P-L)+(1/k-1)*dotQ/Q
             - dz(Z).subs({h0: l1-L*(p1-l1)/(P-L),
                           h1: (p1-l1)/(P-L), q: Q}))


def center():
    X, u, w, f2, g1, g2 = sp.symbols("X u w f2 g1 g2")
    # F'(e)=-w^2, energy coordinate u^2=w^2 X^2 - F''(e) X^3/3 + ...
    shift = u/w+f2*u**2/(6*w**4)
    E = sp.expand(w**2*shift**2-f2*shift**3/3)
    identity("Morse inversion quadratic", E.coeff(u, 2)-1)
    identity("Morse inversion cubic", E.coeff(u, 3))
    damper = sp.expand((g1*shift+g2*shift**2/2)*shift.diff(u))
    identity("linear term of the new damping", damper.coeff(u, 1)-g1/w**2)
    H = g2+g1*f2/w**2
    identity("quadratic term of the new damping", damper.coeff(u, 2)-H/(2*w**3))
    theta = sp.symbols("theta", real=True)
    identity("radial coefficient",
             sp.integrate(sp.sin(theta)**2*sp.cos(theta)**2,
                          (theta, 0, 2*sp.pi))-sp.pi/4)
    h2 = sp.Symbol("h2")
    half = -X+h2*X**2
    identity("half-turn square at zero trace",
             sp.expand(half.subs(X, half)).coeff(X, 2))


def simultaneous():
    x1, x2, y1, y2, D, T, S = sp.symbols("x1 x2 y1 y2 D T S")
    # First moment balance on the two sides in their own coordinates.
    directions = {D: (x1+x2/S)/(y1+S*y2),
                  T: (x1+x2/S)*y1/(y1+S*y2)-x1}
    identity("right split balance", (T+x1-D*y1).subs(directions))
    identity("left split balance", (-S*T+x2-S**2*D*y2).subs(directions))
    R = (x1-x2)/(y2-y1)
    identity("one-nest chord", x1+R*y1-x2-R*y2)
    j1, j2, l1, l2 = sp.symbols("J1 J2 lambda1 lambda2")
    b = (l1/j1+l2/j2)/(x1+x2)
    a = l1/j1-b*x1
    identity("opposite logarithmic rates", -a+b*x2-l2/j2)
    identity("symmetric family alpha", a.subs(
        {j1: sp.pi/4, j2: sp.pi/4, x1: 4/(3*sp.pi), x2: 4/(3*sp.pi),
         l1: sp.Rational(1, 2), l2: sp.Rational(1, 2)}))
    identity("symmetric family beta", b.subs(
        {j1: sp.pi/4, j2: sp.pi/4, x1: 4/(3*sp.pi), x2: 4/(3*sp.pi),
         l1: sp.Rational(1, 2), l2: sp.Rational(1, 2)})-sp.Rational(3, 2))
    a0, l = sp.symbols("a0 l")
    identity("vertical segment bound",
             (1-a0*l**2)**2-(1-l**2)*(1-a0**2*l**2)-l**2*(1-a0)**2)
    U, r = sp.symbols("U r", positive=True)
    identity("unbounded limiting orbit",
             1-r/U+U*(1-(r/U)**2)-(1+U-(r+r**2)/U))


def analytic():
    tau, x = sp.symbols("tau x")
    # q=z^k. Differentiating q^(2/k) S(q) must give 2F in z.
    k = 2-tau
    p = 2/k
    theta = p-1
    a = 4/(k+2)
    b = 1/(k+1)
    qstar = a/b
    sigma = tau**4
    S = sigma+a*x-b*x**2
    identity("conservative force for the distant trial",
             k*(p*S+x*S.diff(x))-2*(sigma+2*x-x**2))
    # Ratios via the beta recursion B(u+1,v)/B(u,v)=u/(u+v).
    X = qstar*(theta+sp.Rational(3, 2))/(theta+3)
    Y = (theta+2)/(qstar*(theta+sp.Rational(1, 2)))
    N0 = (theta+1)*(theta+2)/(a*qstar*(theta+sp.Rational(1, 2)))
    N1ratio = qstar*(theta+sp.Rational(1, 2))/(theta+1)
    identity("M1/M0", X-(tau-6)/(tau-4))
    identity("M-1/M0", Y+(tau-4)**2/(2*(tau-3)*(tau+2)))
    identity("N0/M0", N0+(tau-4)**3/(4*(tau-3)*(tau-2)*(tau+2)))
    identity("N1/N0", N1ratio-(tau-3)*(tau+2)/(tau-4))
    J = 3*sp.sqrt(3)*sp.pi/8
    expression = sp.cancel((X+sigma*N0*N1ratio)/(1+sigma*N0))+tau**6/J+tau**5*Y
    P = (sp.Rational(3, 2)+tau/8+tau**2/32+tau**3/128+tau**4/512
         +4097*tau**5/2048+(8*sp.sqrt(3)/(9*sp.pi)-sp.Rational(32765, 24576))*tau**6
         +200713*tau**7/294912)
    identity("degree-seven polynomial", expression.series(tau, 0, 8).removeO()-P)
    primitive = sp.Rational(2, 3)*((1+x)**sp.Rational(3, 2)-x**sp.Rational(3, 2))-sp.sqrt(x)
    identity("boundary residual derivative",
             primitive.diff(x)-sp.sqrt(1+x)+sp.sqrt(x)+1/(2*sp.sqrt(x)))
    H2 = sp.limit(primitive, x, sp.oo)-primitive.subs(x, 0)
    identity("H(2)", H2+sp.Rational(2, 3))
    identity("coefficient of the fractional term", -X.subs(tau, 0)*H2-1)
    identity("logarithmic coefficient for sigma=tau^4",
             4*theta.diff(tau).subs(tau, 0)-2)
    # Recover all scaled coefficients of the family directly.
    delta, d = tau**2, tau**80
    beta, alpha = sigma*d, P*d
    B, A, D = -beta/delta, delta*alpha, -delta**3*d
    identity("P recovery", -A/B-P)
    identity("Lambda recovery", (2-k)*D/B-tau**5)
    identity("signed damping", A+B*x+(2-k)*D/x+tau**82*(x-P+tau**5/x))


def split_trials():
    """Re-expand both moment corrections in the mixed distant-boundary case."""
    t, X, Y, f, f0, g, g0, c, q, d, d0 = sp.symbols(
        "t X Y f f0 g g0 c q d d0")
    for sigma, label, lam in [(t**2, "finite minimum", 1),
                              (t**4, "divergent minimum", 0)]:
        # Here h0=t^2 and D_1=c-M*t with limiting value c.
        D1 = c-sp.Symbol("M")*t
        P = X-sigma*D1*Y+t**3*(f0-lam*c*g0)
        L = -sigma*D1
        x_trial, y_trial = X+t**3*f, Y+t*g
        beta, alpha = sigma**2*d/L, P*sigma*d/L
        identity("mixed right damping " + label,
                 sigma*(alpha+beta*q+d/q)/beta-P-sigma*q+D1/q)
        identity("mixed left damping " + label,
                 -sigma*(alpha-beta*q/sigma-sigma*d/q)/beta-q-L/q+P)
        scaled = sp.cancel((x_trial+L*y_trial-P)/t**3)
        leading = f-f0-lam*c*(g-g0)
        identity("mixed trial limit " + label, sp.limit(scaled, t, 0, dir="+")-leading)
        identity("mixed residual at the prescribed zero " + label,
                 scaled.subs({f: f0, g: g0})-(lam*c-sigma*D1/t**2)*g0)
        slope = leading.diff(f)*d0-leading.diff(g)*d
        identity("positive mixed slope with d0=f', d=-g' " + label,
                 slope-d0-lam*c*d)


def finite_logarithms():
    """Leading sign tests and the center splitting."""
    u, ell, xb, J, ai, ao, lam, v = sp.symbols(
        "u ell xb J ai ao lam v", positive=True)
    c, w = sp.symbols("c w")
    # Integral of the singular part with t=sqrt(1-Q/q).
    t, Q = sp.symbols("t Q", positive=True)
    q = Q/(1-t*t)
    primitive = sp.log((1+t)/(1-t))-2*t
    identity("inverse-moment primitive after substitution",
             primitive.diff(t)-t*q.diff(t)/q)
    # The parabolic constant is log(4)-2 plus the integral below.
    correction = sp.integrate(-2*t/(1+t), (t, 0, 1))
    identity("parabolic inverse constant",
             sp.expand_log(sp.log(4)-2+correction-sp.log(16)+4, force=True))
    D = xb*ai*u/(2*(lam-1))
    JP = D*(lam*ell-sp.log(ao)+c)
    # coefficient of log(1/u) at Q=uv
    inside = xb*v*u*(ell-sp.log(v))/2+D*(ell-sp.log(v)+c)-JP
    identity("inner finite-loop leading sign", inside.diff(ell)/u-xb*(v-ai)/2)
    outside = D*(lam*ell-sp.log(v)+c)-JP
    identity("outer finite-loop leading sign", outside/D-sp.log(ao)+sp.log(v))
    # Equal exponents, including the double minimum by taking w=ao.
    convex = v-ao+w*(sp.log(ao)-sp.log(v))
    identity("logarithmic mean interpolation",
             convex.subs({v: ai, w: (ai-ao)/(sp.log(ai)-sp.log(ao))}))
    identity("coincident constants yield a critical point",
             convex.diff(v).subs({v: ao, w: ao}))
    identity("second derivative at coincidence",
             convex.diff(v, 2).subs({v: ao, w: ao})-1/ao)
    example = {xb: sp.Rational(2, 5), ai: 5, lam: 2, J: sp.Rational(2, 3),
               ao: 16*sp.exp(-4), c: sp.log(16)-4}
    identity("coefficient beta in the parabolic finite nest", (u**16/D).subs(example)-u**15)
    identity("coefficient P in the parabolic finite nest",
             sp.expand_log((JP/J).subs(example), force=True)-3*u*ell)
    # Put e=u*v in the two second-order jets at the center.
    p, x1, x2, y1, y2 = sp.symbols("p x1 x2 y1 y2")
    X, Y = p+x1*u*v+x2*(u*v)**2/2, 1/p+y1*u*v+y2*(u*v)**2/2
    H = y2-y1*x2/x1
    b = -y1/x1-3*u*H/(2*x1)
    M = b*(X-p)+Y-1/p+H*u**2
    identity("repeated center linear term", sp.expand(M).coeff(u, 1))
    identity("repeated center quadratic term",
             sp.expand(M).coeff(u, 2)-H*(v-1)*(v-2)/2)


def log_pair():
    """Check both moment equations, the sign test and the common segment example."""
    t, Xp, Xm, Yp, Ym, S, J, l = sp.symbols("t Xp Xm Yp Ym S J ell")
    w = -S*(Yp+S*Ym)/(S*Xp+Xm)
    a = -w*Xp-Yp
    identity("second signed row of the two moment targets", a-w*Xm/S-S*Ym)
    wi = S**2*(Ym-Yp)/(Xp-Xm)
    identity("two distant rows of the two moment targets",
             (wi*Xp/S+S*Yp)-(wi*Xm/S+S*Ym))
    W, q, x, y = sp.symbols("W q x y")
    for s in [1, -1]:
        aj = -s*(W*Xp/S+S*Yp)
        scaled = (aj+s*(W*x/S+S*y))*S/(s*W)
        identity(f"signed moment test, side {s}", scaled-x+Xp-S**2*(y-Yp)/W)
    # Recompute the X+Y pair and the two residuals in the shared segment field.
    omega = l+t**4*(sp.Rational(8, 9)-4*l/15)
    k, d, alpha, beta = 2-t**80, t**80, t**160*(2*t**4*omega/5-3*l/2), -t**164*omega
    gamma = (2-k)*d
    a1, w1 = alpha/gamma, beta/gamma
    Xr, Yr = sp.Rational(2, 5), 3*l/2
    Xl, Yl = sp.Rational(3, 2)+t**6/J, sp.Rational(4, 3)+t**2*l/J
    identity("right residual of the common segment family", a1+w1*Xr+Yr)
    identity("left residual of the common segment family",
             a1-w1*Xl/t**4-t**4*Yl-(omega-l)*(2*t**4/5+t**6/J))
    identity("left chord coefficient of the common segment family", t**8/w1+t**4/omega)


def pole_orders():
    """Matched speeds, pole orders, two examples and degree clearing."""
    t, U, r, lam, M, X = sp.symbols("t U r lam M X", positive=True)
    W = lam*(r**2-1) + U*(r**4-1)
    identity("time-moment scaling",
             W-r**2*(U*r**2+lam-U*(U+lam)/(U*r**2)))
    identity("uniform initial error at the start of the tail",
             M*(M+lam)-U*(U+lam)-M*(sp.sqrt(M)+lam/(2*sp.sqrt(M)))**2
             +U*(U+lam)+lam**2/4)
    c4, c5 = sp.symbols("c4 c5", positive=True)
    f, g = c4*U**sp.Rational(3, 2), -c5*sp.sqrt(U)
    identity("stationary ratio for the rescaled distant boundary", f.diff(U)/(-g.diff(U))-3*c4*U/c5)
    identity("root for the rescaled distant boundary", (f+g).subs(U, c5/c4))
    identity("minimum for the rescaled distant boundary", (f+g).diff(U).subs(U, c5/(3*c4)))
    radical = sp.sqrt(X-1/X)
    identity("c4 integration by parts",
             radical-2*(X*radical).diff(X)/3+2/(3*X*radical))
    identity("c5 integration by parts",
             radical/X-2*radical.diff(X)+2/(X**2*radical))
    # Second-order pole: re-expand the analytic part of the ratio without subtracting any logarithm.
    k = 2-t
    theta, a, Qk = 2/k-1, 4/(k+2), 4*(k+1)/(k+2)
    X0 = Qk*(theta+sp.Rational(3, 2))/(theta+3)
    Y0 = (theta+2)/(Qk*(theta+sp.Rational(1, 2)))
    N = (theta+1)*(theta+2)/(a*Qk*(theta+sp.Rational(1, 2)))
    YN = Qk*(theta+sp.Rational(1, 2))/(theta+1)
    J = 3*sp.sqrt(3)*sp.pi/8
    ratio = sp.cancel((X0+t**2*N*YN)/(1+t**2*N))+t**3*(1/J+Y0/2)
    P = sp.Rational(3, 2)+t/8+t**2/32+t**3*(sp.Rational(515, 384)+1/J)
    identity("cubic in the order-two example", ratio.series(t, 0, 4).removeO()-P)
    identity("fractional power logarithm at order two", 2*theta.diff(t).subs(t, 0)-1)
    beta, alpha = 2*t**14, 2*t**12*P
    identity("Lambda in the order-two example", t**4*(2-k)*t**12/beta-t**3/2)
    identity("P recovery in the order-two example", t**2*alpha/beta-P)
    k, P = 2-t**10, sp.Rational(3, 2)+4*t**2/3-t**3/64
    beta, alpha = t**20, t**17*P
    identity("Lambda in the rational family", t**6*(2-k)*t**6/beta-t**2)
    identity("P recovery in the rational family", t**3*alpha/beta-P)
    test = (sp.Rational(3, 2)+t**3*f+t**2*(sp.Rational(4, 3)+t*g)-P)/t**3
    identity("rational field limiting sign test", test-f-g-sp.Rational(1, 64))
    # Clear the mixed coefficients in the two moment equations.
    X1, X2, Y1, Y2, S = sp.symbols("X1 X2 Y1 Y2 S")
    for s2 in [1, -1]:
        chi = X1-s2*X2
        w, a1 = s2*Y2-Y1, s2*(X2*Y1-X1*Y2)
        identity(f"finite first row, relative side {s2}", a1+w*X1+chi*Y1)
        identity(f"finite second row, relative side {s2}", a1+s2*(w*X2+chi*Y2))
    chi = S*X1+X2
    w, a1 = -S*(Y1+S*Y2), S**2*X1*Y2-X2*Y1
    identity("mixed first row without denominator", a1+w*X1+chi*Y1)
    identity("mixed second row without denominator", a1-w*X2/S-chi*S*Y2)
    chi = X1-X2
    w, a1 = S**2*(Y2-Y1), S*(X1*Y2-X2*Y1)
    identity("distant first row without denominator", a1-w*X1/S-chi*S*Y1)
    identity("distant second row without denominator", a1-w*X2/S-chi*S*Y2)


def bands():
    """Normalized tests on the polynomial families in the logarithmic intervals."""
    t, W, H, j, l, X, Y, R = sp.symbols("t W H J ell X Y R")
    # y_Q-y_*=delta*log(1/r)/J at leading order. R stands for the
    # ordinary shift, after subtracting the analytic and tau^6 terms.
    for delta_s, xbar, ystar in [(sp.Integer(1), X, 0),
                                  (t**2, X+t**6/j, sp.Rational(4, 3))]:
        D_s = delta_s**2*t
        P = xbar+D_s*ystar+delta_s**3*W/j
        yq = ystar+delta_s*l/j
        identity(f"normalized nest balance, delta={delta_s}",
                 j*(xbar+R+D_s*yq-P)/delta_s**3 - (j*R/delta_s**3+t*l-W))
    # Divide alpha and beta by gamma, then multiply the difference by -s.
    for side, sigma_s in [(1, 1), (-1, H)]:
        a, b = -R*W, -H*W
        a_end = -side*(b*X/sigma_s + sigma_s*Y)
        height = (side*R+H*X/sigma_s)*W-sigma_s*Y
        identity(f"split height difference on side {side}", -side*(a-a_end)-height)


def prescribed_jets():
    """The two tests and the distant label for cluster sets."""
    d, w, x, y, xb, yb, xi, yi = sp.symbols("delta w x y X_a Y_a x_i y_i")
    S = d**2
    gamma = sp.Symbol("gamma")
    alpha, beta = sp.symbols("alpha beta")
    P, Lambda = S*alpha/beta, S**2*gamma/beta
    E = P-xb-Lambda*yb
    identity("coefficient numerator in the boundary test",
             beta*E - (S*alpha-beta*xb-S**2*gamma*yb))
    identity("comparison for the ratio E/(Lambda*delta)",
             E/(Lambda*d) - (S*alpha-beta*xb-S**2*gamma*yb)/(gamma*d**5))
    for s in (1, -1):
        balance = -s*gamma*(w*xi+yi)+s*(gamma*w*x+gamma*y)
        identity(f"finite oscillatory family, side {s}",
                 balance/(s*gamma)-(w*(x-xi)+y-yi))
    B = -yi-w*xb-S*yb
    balance = -gamma*yi-gamma*w*x-S*gamma*y
    identity("distant test in the oscillating family",
             balance/(gamma*d**3)-(B-w*(x-xb))/d**3+(y-yb)/d)
    u, t = sp.symbols("u t")
    D = t+u/(u+2*(1-t))
    label = 2*(D-D.subs(t, 0))/(2-D.subs(t, 0))
    identity("label at t=0", label.subs(t, 0))
    identity("label at t=1", label.subs(t, 1)-2)
    identity("derivative of boundary label",
             label.diff(t)-2*(1+2*u/(u+2*(1-t))**2)/(2-D.subs(t, 0)))


def degree_inventory():
    """Degrees of the coefficients including kd."""
    t, L, Xb, Yb, J, x0, y0, f, g = sp.symbols("t L Xb Yb J x0 y0 f g")
    s = t**4
    base = {"B": (Xb, L/J), "C": (x0-t, y0+t), "O": (x0, y0)}
    far = {"c": (2-t, sp.Rational(1, 2)), "o": (x0, y0),
           "I": (Xb+t**3*f, Yb+t*g), "R": (Xb+t**6*f, Yb+t**2*g),
           "Z": (Xb+t**6/J, Yb+t**2*L/J)}
    def degree(chi, W, A):
        k = 2-t**7
        if sp.cancel(chi.subs(t, 0)) == 0:
            raise ArithmeticError("vanishing denominator")
        outputs = [sp.Poly(sp.cancel(v), t, L) for v in
                   (t**2*chi*k, t**9*W, t**9*A)]
        if outputs[0].degree(L) > 0 or max(p.degree(L) for p in outputs) > 1:
            raise ArithmeticError("logarithmic degree")
        return max(p.degree(t) for p in outputs)

    # Distinguish constants on the two sides even for the two-loop type.
    x, y, Jp = sp.symbols("Xplus Yplus Jplus")
    finite, mixed, distant = [], [], []
    for kind, (u, v) in base.items():
        for side in [1, -1]:
            if kind == "B" and side == 1:
                continue
            X, Y = x, L/Jp
            finite.append(degree(X-side*u, side*v-Y, side*(u*Y-X*v)))
        for other, (X, Y) in far.items():
            if kind != "B" and other != "Z":
                continue
            mixed.append(degree(s*u+X, -s*(v+s*Y), s**2*u*Y-X*v))
    X, Y = far["Z"]
    for kind, order in [("c", 0), ("o", 0), ("I", 3), ("R", 6)]:
        u, v = far[kind]
        D = t**order
        distant.append(degree(sp.cancel((u-X)/D), s**2*(Y-v)/D, s*(u*Y-X*v)/D))
    if max(finite+mixed+distant) != 20:
        raise ArithmeticError("logarithmic realization bound")
    # Uniform polynomial bound. For X_b and Y_b we may use symbols.
    # Constants represent the prescribed levels and the values of f,g.
    # M is the coefficient of the optional correction at a repeated level.
    D, M = sp.symbols("D M")
    # The entries are n, a, D0 and P_* for Lambda=t**a*D0.
    constructions = [
        (2, 2, -D+M*t, Xb+t**2*(-D+M*t)*Yb+t**3*f),      # finite, R
        (2, 0, D-M*t, Xb+(D-M*t)*(Yb+t*g)),              # distant regular or center, R
        (2, 2, D, Xb+t**2*D*Yb+t**3*f+M*t**4),           # R, R
        (2, 1, D, Xb+t*D*(Yb+t*g)),                      # I, R
        (3, 3, -D+M*t, Xb+t**3*(-D+M*t)*Yb+t**3*f),      # finite, I
        (3, 0, D-M*t, Xb+(D-M*t)*(Yb+t*g)),              # distant regular or center, I
        (3, 2, D, Xb+t**2*D*Yb+t**3*f),                  # I, I
    ]
    poly = []
    for n, a, D0, P in constructions:
        sigma = t**n
        k = 2-t**10
        d = t**4*D0
        Lambda = t**a*D0
        beta = sp.cancel(sigma**2*(2-k)*d/Lambda)
        alpha = sp.cancel(P*beta/sigma)
        actual = [sp.Poly(z, t).degree() for z in (sigma, k, k*d, beta, alpha)]
        bound = max(15, 14+2*n-a, 14+n-a+sp.Poly(P, t).degree())
        require(max(actual) <= bound <= 20, "degree after clearing denominators")
        poly.append(max(actual))
    # Z, Z uses the cubic P_* at order two. The remaining pairs below
    # both boundaries use Taylor polynomials through degree twelve.
    cubic = sp.Rational(3, 2)+t/8+t**2/32+t**3*(sp.Rational(515, 384)+1/J)
    coeffs = (t**2, 2-t, (2-t)*t**12, 2*t**14, 2*t**12*cubic)
    require(max(sp.Poly(z, t).degree() for z in coeffs) == 15, "degree for Z, Z")
    poly.extend([15, 12])
    require(max(poly) == 20, "uniform polynomial degree")
    print("Maximum degrees in the constructions. Polynomial", max(poly),
          "and with one logarithm (finite, mixed, distant)",
          (max(finite), max(mixed), max(distant)))


def inventory():
    for sides, expected, restricted in [
            (["COB"], (6, 0, 0), 3),
            (["COB", "COB"], (6, 6, 9), 10),
            (["COB", "COIRZ"], (6, 15, 15), 22)]:
        labels = [(s, l) for s, options in enumerate(sides) for l in options]
        pairs = list(combinations_with_replacement(labels, 2))
        counts = Counter(x[0]+y[0] for x, y in pairs)
        actual = (counts[0], counts[2], counts[1])
        if actual != expected:
            raise ArithmeticError((sides, actual))
        possible = [(x, y) for x, y in pairs if "B" not in (x[1], y[1])
                    and (x[1] == "Z") == (y[1] == "Z")]
        if len(possible) != restricted:
            raise ArithmeticError("analytic row mismatch")
        print(f"  {sides}: nests and split {actual}, total {len(pairs)}, analytic {restricted}")


def tangent():
    x, y, b, c = sp.symbols("x y b c")
    p00, p10, p01, p20, p11, p02 = sp.symbols("p00 p10 p01 p20 p11 p02")
    t00, t10, t01, t20, t11, t02 = sp.symbols("t00 t10 t01 t20 t11 t02")
    raw = sp.Matrix([p00+p10*x+p01*y+p20*x**2+p11*x*y+p02*y**2,
                     t00+t10*x+t01*y+t20*x**2+t11*x*y+t02*y**2])
    base = sp.Matrix([2*x*y, 1+b*x+c*x**2-y*y])
    l = p02/3
    # Y -> Y + epsilon*U, multiplication of the field by 1+epsilon*t02.
    change = sp.Matrix([l*y+p01/2, ((p20+l*c)*x+p10+l*b)/2])
    J = lambda vector: vector.jacobian([x, y])
    new = raw+J(change)*base-J(base)*change+t02*base
    identity("normal first component", new[0]-(p00+l)-(p11+2*t02)*x*y)
    identity("normal quadratic y coefficient", new[1].expand().coeff(y, 2))
    identity("normal quadratic x coefficient", new[1].expand().coeff(x, 2)-t20-c*t02)
    identity("divergence to first order", sp.trace(J(new))-sp.trace(J(raw)))
    identity("d to first order", new[0].subs({x: 0, y: 0})/2-(p00+p02/3)/2)
    identity("negative kappa to first order", sp.trace(J(new)).expand().coeff(y)-p11-2*t02)


def shear():
    x, y, X, Y, t, b0, c0, a, h, j, e, chi, l, A, B, C, alpha, k1, lam = sp.symbols(
        "x y X Y t b0 c0 a h j e chi l A B C alpha k1 lam")
    psi = -(chi+k1)/2
    P = a+h*x+j*y+e*x*x+chi*x*y+3*l*y*y
    T = A+B*x+C*x*x+(alpha-h)*y-2*e*x*y+psi*y*y
    f = 2*x*y+t*P
    g = 1+b0*x+c0*x*x-y*y+t*T
    identity("linear divergence", f.diff(x)+g.diff(y)-t*(alpha-k1*y))
    cc = c0+t*C
    E = t*e+lam*cc
    M = 2+t*chi-2*t*lam*e-2*lam*E
    H = t*h+lam*(b0+t*B)
    L = t*a+lam*(1+t*A)
    J = t*j+t*lam*(alpha-h)-lam*H
    shear_eq = 3*t*l-(3+t*(chi-psi))*lam+3*t*e*lam**2+cc*lam**3
    identity("sheared first polynomial",
             (f+lam*g).subs(x, X-lam*y)-L-H*X-J*y-E*X**2-M*X*y-shear_eq*y*y)
    scale_inv = 1-t*psi-2*t*e*lam-cc*lam**2
    identity("time factor and kappa", 2*scale_inv-M-t*k1)
    w, tx, ty = sp.symbols("w tx ty")
    new_y = Y-w*X-ty
    new_x = X-tx-lam*new_y
    new_g = g.subs({x: new_x, y: new_y}, simultaneous=True).expand()
    identity("remaining square", new_g.coeff(Y, 2)+scale_inv)
    new_c = cc*(1+lam*w)**2+2*t*e*(1+lam*w)*w-(1-t*psi)*w**2
    identity("second component x square", new_g.coeff(X, 2)-new_c)
    identity("no far side with C=0 and nonzero e",
             new_c.subs({C: 0, c0: 0, w: t*e/2, lam: t*l}).expand().coeff(t, 2)-3*e**2/4)
    # Work with independent polynomial coefficients for the triangular change.
    M, E, H, J, L = sp.symbols("M E H J L")
    tx = J/M
    ty = (H-2*E*tx)/M
    newy = Y-E*X/M-ty
    normal = L+H*(X-tx)+J*newy+E*(X-tx)**2+M*(X-tx)*newy
    identity("translation and y change", normal-M*X*Y-L+tx*H-tx**2*E)


def distant():
    t, A, B, h, k, d, a, r = sp.symbols("t A B h k d a r")
    psi = -k/2
    lam = t+t*t*psi/3
    sig = t+t*t*psi
    bminus = 2+(2*psi-B)*t
    P = sig*(t*h+lam*(-2+t*B))/(-t*lam)
    X = bminus*(6-t*k)/(2*(4-t*k))
    def first(expr):
        return expr.series(t, 0, 2).removeO().expand()
    identity("first P jet", first(P)-(2-h)-((2-h)*psi-B+h*psi/3)*t)
    identity("first boundary mismatch",
             first(P-X-sig*d*4/3).subs(h, sp.Rational(1, 2))-t*(-B/4-5*k/24-d*4/3))
    identity("concrete line B", (-B/4-5*k/24-d*4/3).subs(
        {k: 1, B: -sp.Rational(133, 6), d: 4}))
    M = sp.Symbol("M")
    w = -lam*t/M
    D = sig**2*(t*a+lam*(1+t*A))/(M*w)
    identity("A0 variation", D.diff(A)+sig**2)
    # Terms depending on A0 alone in the scaled center trace.
    pplus = sp.Rational(1, 2)+t*A/2
    scaled = 2+sig*pplus-(r+t*A)/pplus
    identity("right center trace variation", first(scaled).coeff(t).diff(A)+2*(1-r))
    pminus = bminus+t/2
    identity("distant center trace", first(pminus-sig*r/pminus-P.subs(h, 0))-t*(1-r)/2)
    u, K1, K2, X = sp.symbols("u K1 K2 X")
    a = u*(1+u)
    ww = X+1-a/X
    wpw = ww.diff(X)/2
    identity("compact inverse integral", ww/X-2*wpw-(1/X-2*a/X**2))
    identity("compact ordinary integral",
             ww-2*(ww+X*wpw)/3-2*wpw/3+a*(2/X+1/X**2)/3)
    f = a*(2*K1+K2)/2
    g = K1-2*a*K2
    identity("stationary ratio", 2*(f+3*K1*g/(2*K2))/K2-
             (3*(K1/K2)**2-4*a*K1/K2+a))
    identity("sign at u=1", (f+4*g).subs(u, 1)-6*K1+15*K2)
    # Clear the denominators in the expression for a paired mean.
    b, c = sp.symbols("b c")
    s = (b**2-1)/2
    identity("paired mean reduction",
             sp.rem((2*(s*c+(1-s)*b)*(b+c)-(b+c)**2+2*(1-2*s)**2).expand(),
                    c**2+b**2-4, c))
    if not bool(sp.simplify(sp.Rational(1, 2) -
                (1+1/sp.sqrt(3))/(2*sp.sqrt(2)*(4+2*sp.sqrt(3)))
                > sp.Rational(2, 5))):
        raise ArithmeticError("paired mean bound")


def finite():
    p, w, c, m, t, q = sp.symbols("p w c m t q")
    l = -2*p/(3*w)
    identity("cancel the first moment derivative", 1/(2*p*w)+l*3/(4*p**2))
    z = sp.Symbol("z")
    identity("effect of slope change",
             (1/(2*p*(w+z))+l*3/(4*p**2)).diff(z).subs(z, 0)+1/(2*p*w**2))
    identity("positive inverse coefficient",
             (p**2+l).subs(w, (1-c*p**2)/p)-p**2*(1-3*c*p**2)/(3*(1-c*p**2)))
    lam = -t/6+t**2/36
    H = -t+lam*(-2-t*m)
    L = t/4+lam*(1+t*(1+m/2))
    p0 = sp.Rational(1, 2)
    p1 = (1+t)/2
    k = 2-t
    ca = sp.Rational(1, 12)-t*(sp.Rational(5, 36)+m/12)
    def first(expr):
        return expr.series(t, 0, 2).removeO()
    identity("near-center damping",
             first(H/t+q+L/(t*q))-q+sp.Rational(2, 3)-t*(m/6-sp.Rational(1, 18))-ca/q)
    # Force F=z*(rho+b*q), G/mu=H/t+q+ca/q, q=z**k.
    g = H/t+q+ca/q
    identity("trace lacks linear term", first(g.subs(q, p1)))
    def dz(expr):
        return expr.diff(z)+expr.diff(q)*k*q/z
    F = z*(1+t*(m+1)/2+(-2+t*(1-m))*q)
    identity("linearized force at the moving center",
             first(dz(F).subs(q, p1))+2+m*t)
    Hc = dz(dz(g))-dz(g)*(k+1)/z
    Hc1 = Hc.subs({q: p1, z: p1**(1/k)})
    identity("first focus coefficient", first(Hc1)+t*(16+4*m))
    identity("equilibrium ordinate", 2*p0*(-sp.Rational(1, 2**2)/(2*p0))
             +sp.Rational(1, 2)**2)
    weight = (q-sp.Rational(2, 3)+1/(12*q))/sp.sqrt(q)
    identity("quartic from the density", weight.diff(q, 4).subs(q, p0)/24-10*sp.sqrt(2)/3)
    r = sp.Symbol("r")
    result = sp.Rational(1, 2)+(-16-4*8)*r**2/16+sp.sqrt(2)*(10*sp.sqrt(2)/3)*r**4/16
    identity("scaled displacement", result-(sp.Rational(1, 2)-3*r**2+5*r**4/12))
    for sign in (1, -1):
        identity("root of scaled displacement "+str(sign),
                 result.subs(r**2, (18+sign*7*sp.sqrt(6))/5))


def pole_inventory():
    """Enumerate the four order classes using the conditions on the levels."""
    counts = []
    for n in (1, 2, 3, 4):
        allowed = set()
        for a, b in combinations_with_replacement("COcoIRZ", 2):
            pair = a+b
            if "Z" in pair and (pair != "ZZ" or n % 2):
                continue
            if n <= 2 and pair in {"cI", "oI", "II"}:
                continue
            if n == 1 and pair == "IR":
                continue
            allowed.add(pair)
        counts.append(len(allowed))
        if n == 1:
            lines = allowed-{"Cc", "cc", "co", "oo", "cR", "oR"}
            require(len(lines) == 11, "parabolic line count")
            print("Types on lines (lower-case for distant center or oval):", sorted(lines))
    require(counts == [17, 19, 21, 22], "pole-order counts")
    print("Numbers for pole orders 1, 2, odd >=3, even >=4:", counts)


def algebra():
    groups = [
        (78, (reduction, passage, examples, center_coefficients,
              curvature, determinant_identities)),
        (96, (variations, center, simultaneous, analytic, split_trials,
              finite_logarithms, log_pair, pole_orders, bands, prescribed_jets)),
        (36, (tangent, shear, distant, finite)),
    ]
    checked.clear()
    for count, tasks in groups:
        start = len(checked)
        for task in tasks:
            initial = len(checked)
            task()
            print(f"  {task.__name__}: {len(checked)-initial} identities")
        require(len(checked)-start == count, "number of identities")
    print(f"Verified {len(checked)} identities using SymPy {sp.__version__}.")
    inventory()
    pole_inventory()
    degree_inventory()


# Taylor enclosures on the horizontal section

@dataclass(frozen=True)
class Field:
    """q'=a0+a1 q+a2 q u+a3 u^2, u'=b0+b1 q+b2 u+b3 q^2+b4 q u-u^2."""
    a0: arb
    a1: arb
    a2: arb
    a3: arb
    b0: arb
    b1: arb
    b2: arb
    b3: arb
    b4: arb

    def rhs(self, q, u):
        return (self.a0+self.a1*q+self.a2*q*u+self.a3*u*u,
                self.b0+self.b1*q+self.b2*u+self.b3*q*q+self.b4*q*u-u*u)

    def series(self, q, u, direction, degree):
        """Successive coefficients of the solution for increasing elapsed time."""
        x, y = [q], [u]
        zero = arb(0)
        for n in range(degree):
            xx = sum(x[j]*x[n-j] for j in range(n+1))
            xy = sum(x[j]*y[n-j] for j in range(n+1))
            yy = sum(y[j]*y[n-j] for j in range(n+1))
            a = self.a0 if n == 0 else zero
            b = self.b0 if n == 0 else zero
            x.append(direction*(a+self.a1*x[n]+self.a2*xy+self.a3*yy)/(n+1))
            y.append(direction*(b+self.b1*x[n]+self.b2*y[n]+self.b3*xx
                                +self.b4*xy-yy)/(n+1))
        return x, y

    def divergence_primitive(self, x, y):
        # Integrate divergence of the original field in positive elapsed time,
        # also along the reversed arc. The last coefficient is an enclosure.
        coeffs = [self.b4*q+(self.a2-2)*u for q, u in zip(x, y)]
        coeffs[0] += self.a1+self.b2
        return [arb(0)]+[value/(j+1) for j, value in enumerate(coeffs)]


def escaping():
    d = arb(1)/64
    k = 2+d
    return Field(-k*d**4, arb(0), k, arb(0), d**2, arb(2),
                 d**5*(d-arb(5)/2), arb(-1), d**5)


def bounded():
    e = arb(1)/32
    return Field(-e, e, 2-3*e, e, arb(1), arb(0), arb(0), arb(-3), -arb(313)/5000)


def horner(coeffs, time):
    result = coeffs[-1]
    for c in reversed(coeffs[:-1]):
        result = result*time+c
    return result


@dataclass(frozen=True)
class Integrator:
    field: Field
    step: arb
    order: int
    lower_bound: arb

    def enclose_step(self, q, u, direction):
        # The solution stays inside this box by the first-exit argument.
        radius = arb(1)/4
        padding = arb(0, radius)
        Q, U = q+padding, u+padding
        dq, du = self.field.rhs(Q, U)
        require(abs(dq)*self.step < radius and abs(du)*self.step < radius,
                "the enclosure box is too small")
        x, y = self.field.series(q, u, direction, self.order-1)
        X, Y = self.field.series(Q, U, direction, self.order)
        # For an autonomous polynomial ODE the next Taylor coefficient at
        # any intermediate point belongs to these last two balls.
        x.append(X[-1])
        y.append(Y[-1])
        return x, y

    def first_hit(self, q, direction):
        """First meeting with u=0 after departure, for every initial q in the ball."""
        u, total = arb(0), arb(0)
        interval = arb(0).union(self.step)
        for j in range(1200):
            x, y = self.enclose_step(q, u, direction)
            q_range, u_range = horner(x, interval), horner(y, interval)
            require(q_range > self.lower_bound and q_range < 4, "unverified horizontal range")
            q, u = horner(x, self.step), horner(y, self.step)
            primitive = self.field.divergence_primitive(x, y)
            if j == 0:
                require(self.field.rhs(q_range, u_range)[1] > 0 and direction*u > 0,
                        "entrance may not be transverse")
            elif not (direction*u_range > 0):
                # d(direction*u)/d(elapsed time)=the original second component.
                require(self.field.rhs(q_range, u_range)[1] < 0, "possible multiple hit")
                if not (direction*u > 0):
                    require(direction*u < 0, "unresolved event at a step endpoint")
                    lo, hi = arb(0), self.step
                    for _ in range(160):
                        mid = (lo+hi)/2
                        signed_u = direction*horner(y, mid)
                        if signed_u > 0:
                            lo = mid
                        elif signed_u < 0:
                            hi = mid
                        else:
                            break  # The existing bracket is still rigorous.
                    times = lo.union(hi)
                    hit = horner(x, times)
                    return hit, total+horner(primitive, times)
            total += horner(primitive, self.step)
        raise ArithmeticError("no first return proved")

    def gap(self, q):
        top, first = self.first_hit(q, 1)
        bottom, second = self.first_hit(q, -1)
        # If the two hits coincide, the reverse of the backward arc completes
        # the period. Then the sum is the logarithm of the Floquet multiplier.
        return top-bottom, first+second

    def check(self, center, denominator, left_sign, log_bounds):
        lower, upper = center-1, center+1
        require(0 < lower < upper and denominator > 0, "invalid bracket")
        lo, hi = arb(lower)/denominator, arb(upper)/denominator
        gap_lo, _ = self.gap(lo)
        gap_hi, _ = self.gap(hi)
        require(left_sign*gap_lo > 0 and left_sign*gap_hi < 0, "gap signs")
        _, log_multiplier = self.gap(lo.union(hi))
        # Rational bounds for the logarithm of the multiplier.
        low, high, scale = log_bounds
        require(scale > 0 and low < high and low*high > 0, "invalid log bounds")
        require(arb(low)/scale < log_multiplier and log_multiplier < arb(high)/scale,
                "log multiplier outside its stated interval")
        print(f"  q in [{lower}, {upper}] / {denominator}")
        print(f"    signed gaps {gap_lo} and {gap_hi}")
        print(f"    log multiplier {log_multiplier}")
        print(f"    multiplier {log_multiplier.exp()}")
        return gap_lo, gap_hi, log_multiplier


def return_map_sweep(bits, divisions, order):
    ctx.prec = bits
    step = arb(1)/divisions
    print(f"{bits} bits, step 1/{divisions}, order {order}")
    # Each row gives the integer center, gap sign at the left end, and the
    # lower numerator, upper numerator and denominator of the printed bounds.
    models = [
        ("Escaping example at delta=1/64", escaping(), arb(1)/8, 10**20, [
            (13452117817353978327, 1, (120710, 120712, 10**13)),
            (159426739542958594845, -1, (-332535, -332532, 10**16))]),
        ("Bounded example", bounded(), arb(0), 10**12, [
            (21113374741, -1, (-90768, -90766, 10**6)),
            (38355940205, 1, (18367, 18369, 10**6))])]
    results = []
    for name, field, lower_bound, denominator, brackets in models:
        print(name)
        solver = Integrator(field, step, order, lower_bound)
        require(brackets[0][0]+1 < brackets[1][0]-1, "brackets intersect")
        for center, gap_sign, log_bounds in brackets:
            results.extend(solver.check(center, denominator, gap_sign, log_bounds))
        print(f"  Certified {lower_bound.str(5)} < q < 4 on all integrated arcs.")
    return results


def return_map_checks():
    first = return_map_sweep(192, 32, 36)
    second = return_map_sweep(256, 64, 40)
    require(len(first) == len(second) == 12 and all(
            x.overlaps(y) for x, y in zip(first, second)), "inconsistent enclosures")
    print("Two hyperbolic cycles certified for each fixed field in both runs.")


# Three symmetric fields and a pair with one distant cycle


def scaled(side, k, d, b, c, alpha, beta, delta):
    """Normal form with rho=1 in (q,Y)=(side*delta**2*x,delta*y)."""
    D = side * delta**3 * d
    return Field(k*D, arb(0), k, arb(0), delta**2, side*b, delta*alpha,
                 c/delta**2, side*beta/delta)


def symmetric(side, exponent):
    u = arb(1) / 2**exponent
    beta = arb(3)/2 * u**2 * (1/u).log()
    return scaled(side, 2+u, u, 0, -3, 0, beta, arb(1))


def mixed(side):
    d = arb(1) / 64
    return scaled(side, 2+d, d, -2, -d*d, 3*d*d, 12*d**4/7,
                  d if side < 0 else arb(1))


def split_sweep(bits, denominator, order):
    """Denominator here refers to the time step. q brackets use 10**16."""
    ctx.prec = bits
    step = arb(1) / denominator
    print(f"{bits} bits, time step 1/{denominator}, order {order}")
    answers = []
    # Each pair of computations uses exactly the same field on both sides.
    # The last three entries give the two numerators and the common denominator.
    rows = [(8, 310079516005331, 80058, 80061, 10**8),
            (12, 66549551866595, 16764, 16767, 10**9),
            (16, 15887539623960, 28701, 28705, 10**11)]
    for exponent, center, lo, hi, scale in rows:
        for s in (1, -1):
            print(f"Logarithmic family, u=2^(-{exponent}), side {s:+d}")
            solver = Integrator(symmetric(s, exponent), step, order, arb(0))
            bounds = (-hi, -lo, scale) if s == 1 else (lo, hi, scale)
            answers.extend(solver.check(center, 10**16, -s, bounds))
    rows = [(1, 900686124954392, (-25453, -25451, 10**7)),
            (-1, 6777202824521779, (63391, 63394, 10**10))]
    for s, center, bounds in rows:
        print(f"Finite and distant pair, delta=1/64, side {s:+d}")
        solver = Integrator(mixed(s), step, order, arb(0) if s > 0 else arb(1)/2)
        answers.extend(solver.check(center, 10**16, -s, bounds))
    return answers


def split_checks():
    first = split_sweep(192, 32, 36)
    second = split_sweep(256, 64, 40)
    require(len(first) == len(second) == 24, "incomplete calculations")
    require(all(a.overlaps(b) for a, b in zip(first, second)), "inconsistent bounds")
    print("Four fixed fields. Each has two hyperbolic cycles in opposite half-planes.")


# Two lines and five threshold brackets

@dataclass(frozen=True)
class GeneralFirst(Field):
    """Add a4*q^2 to the first component."""
    a4: arb

    def rhs(self, q, u):
        f, g = super().rhs(q, u)
        return f+self.a4*q*q, g

    def series(self, q, u, direction, degree):
        x, y = [q], [u]
        for n in range(degree):
            xx = sum(x[j]*x[n-j] for j in range(n+1))
            xy = sum(x[j]*y[n-j] for j in range(n+1))
            yy = sum(y[j]*y[n-j] for j in range(n+1))
            a = self.a0 if n == 0 else arb(0)
            b = self.b0 if n == 0 else arb(0)
            x.append(direction*(a+self.a1*x[n]+self.a2*xy+self.a3*yy+self.a4*xx)/(n+1))
            y.append(direction*(b+self.b1*x[n]+self.b2*y[n]+self.b3*xx
                                +self.b4*xy-yy)/(n+1))
        return x, y

    def divergence_primitive(self, x, y):
        coeffs = [(self.b4+2*self.a4)*q+(self.a2-2)*u for q, u in zip(x, y)]
        coeffs[0] += self.a1+self.b2
        return [arb(0)]+[value/(j+1) for j, value in enumerate(coeffs)]


def two_small(t):
    # Parabolic base, the repeated-center choice with m_1=8.
    r = 1/(1+t/2)
    return GeneralFirst(t*r/4, -t*r, 2*r, -t*r/2, (1+5*t)*r,
                        -(2+8*t)*r, t*r, arb(0), -2*t*r, t*r)


def two_far(t):
    # Coordinates (q,Y)=(-t*x,sqrt(t)*y). This uses the raw line, no shear.
    # d_*=4, B_0=-5/6-64/3=-133/6, A_0=-60.
    r = 1/(1+t/2)
    v = t*t.sqrt()
    return Field(5*t*v*r, v*r/2, 2*r, -3*v*r, t*(1-60*t)*r,
                 (2+133*t/6)*r, -v*r/2, -r, arb(0))


def verify_orbits(bits, divisions, order):
    ctx.prec = bits
    answers = []
    print(f"{bits} bits, step 1/{divisions}, order {order}")
    cases = [
        ("Finite line at epsilon=1/128", two_small(arb(1)/128),
         [(27667229845824506022, 1, (186842, 186845, 10**12)),
          (46810717143242612386, -1, (-37135, -37131, 10**13))]),
        ("Distant line at epsilon=1/256", two_far(arb(1)/256),
         [(225999631815621358, 1, (37254, 37256, 10**9)),
          (904692735575630846, -1, (-68953, -68950, 10**10))])]
    for name, field, rows in cases:
        print(name)
        solver = Integrator(field, arb(1)/divisions, order, arb(0))
        require(rows[0][0]+1 < rows[1][0]-1, "disjoint intervals")
        for center, gap_sign, log_bounds in rows:
            answers.extend(solver.check(center, 10**20, gap_sign, log_bounds))
    return answers


def moment_ratio(u, direct):
    """Enclose K1/K2 by direct quadrature or complete elliptic integrals."""
    if direct:
        def moment(index):
            def integrand(x, analytic):
                sn = (x*(arb.pi()/2)).sin()
                w = u+(1+u)*sn*sn
                return (sn*sn if index else 1) / w.sqrt(analytic=analytic)
            tol = arb(2)**(-110)
            ball = acb.integral(integrand, 0, 1, abs_tol=tol, rel_tol=tol,
                                eval_limit=300000, depth_limit=256, deg_limit=96)
            require(ball.is_finite() and ball.imag.contains(0), "K integral")
            return ball.real
        return u*moment(0)/moment(1)
    parameter = acb(-(1+u)/u)
    K = parameter.elliptic_k()
    E = parameter.elliptic_e()
    answer = u*parameter*K/(K-E)
    require(answer.is_finite() and answer.imag.contains(0), "complete elliptic integrals")
    return answer.real


def thresholds(direct):
    ctx.prec = 192 if direct else 288
    print("Enclosures via " + ("direct quadrature" if direct else "complete elliptic integrals"))
    # [m/10^12,(m+1)/10^12] is a rigorous bracket, no point root finder needed.
    tests = [("u_c", 266601289104, 1, lambda a, r: r-2*a),
             ("u_*", 958435248510, 1, lambda a, r: 3*r*r-4*a*r+a),
             ("C,R(u)", 53234350078, -1, lambda a, r: 2*a*(1+2*r)-3*(r-2*a)),
             ("Phi=4, outer", 544795736299, 1, lambda a, r: a*(1+2*r)+8*(r-2*a)),
             ("Phi=4, inner", 1983778324400, -1, lambda a, r: a*(1+2*r)+8*(r-2*a))]
    data = []
    for label, m, sign, expression in tests:
        u = arb(m)/10**12
        v = arb(m+1)/10**12
        values = []
        for x in (u, v):
            a, r = x*(1+x), moment_ratio(x, direct)
            val = expression(a, r)
            values.append(val)
        require(sign*values[0] > 0 and sign*values[1] < 0, "bracket "+label)
        print(f"  {label} in ({m},{m+1})/10^12; signs {values[0].str(9)}, {values[1].str(9)}")
        data.extend(values)
    return data


def line_checks():
    direct = thresholds(True)
    via_elliptic = thresholds(False)
    require(len(direct) == len(via_elliptic) == 10 and all(
        a.overlaps(b) for a, b in zip(direct, via_elliptic)), "threshold enclosures")
    first = verify_orbits(224, 32, 36)
    second = verify_orbits(288, 48, 40)
    require(len(first) == len(second) == 12 and all(
        a.overlaps(b) for a, b in zip(first, second)), "line orbit enclosures")
    print("Five brackets and two lines each with two hyperbolic cycles verified.")


# Weighted areas for a finite oval and a distant boundary


def quadrature(func, parts, tol_bits):
    total = acb(0)
    tol = arb(2)**(-tol_bits)
    for i in range(parts):
        lo, hi = arb(i)/parts, arb(i+1)/parts
        term = acb.integral(func, lo, hi, abs_tol=tol, rel_tol=tol,
                            eval_limit=300000, depth_limit=256, deg_limit=96)
        require(term.is_finite() and term.imag.contains(0), "quadrature")
        total += term
    return total.real


def mixed_constant(parts, tol_bits):
    """f_1(1)-g_1(1)/2, after inverting the unbounded range."""
    def integrand(v, analytic):
        w = 1-v*v
        h = v*((2-v*v)*(1+2*w*w)).sqrt(analytic=analytic)
        return 2*v*(27/(4*(h+1+w*w/2))-(1-2*w*w)/(1+h))
    J = 3*arb(3).sqrt()*arb.pi()/8
    return (arb(7)/2+quadrature(integrand, parts, tol_bits))/J


def mixed_integral(side, t, Q, P, parts, tol_bits):
    sigma = t*t
    if side == 1:
        require(arb(1)/16 <= Q <= arb(3)/32, "finite turn")
    else:
        require(sigma <= Q <= sigma*(1+t), "distant turn")

    def weight(q):
        return P+sigma*q-1/(2*q) if side == 1 else q-P-sigma/(2*q)

    comparison = weighted_area(side, sigma, Q, weight, parts, tol_bits)
    return comparison+arb(0, t**35)


def weighted_area(side, sigma, Q, weight, parts, tol_bits):
    """Conservative integral for either scaled side of the parabolic base."""
    # H(q) = a*q+b*q^2-c*q^3. Remove q-Q before solving for the other end.
    if side == 1:
        a, b, c = arb(1), arb(-1), sigma/3
    else:
        a, b, c = sigma, arb(1), arb(1)/3
    u, v = b-c*Q, a+b*Q-c*Q*Q
    R = 2*v/((u*u+4*c*v).sqrt()-u)
    require(arb(3)/4 < R < 1 if side == 1 else arb(5)/2 < R < arb(7)/2,
            "opposite turn")
    require(c*(2*Q+R)-b > 0, "positive square root")

    def integrand(x, analytic):
        y = x*(arb.pi()/2)
        sc = y.sin()*y.cos()
        q = Q+(R-Q)*y.sin()**2
        W = weight(q)
        rad = (c*(q+Q+R)-b)/q
        return arb.pi()*(R-Q)**2*sc**2*W*rad.sqrt(analytic=analytic)

    return quadrature(integrand, parts, tol_bits)


def mixed_bounds(t, P):
    sigma = t*t
    require(arb(1)/4096 <= t <= arb(1)/256, "parameter range")
    require(arb(149)/100 < P < arb(151)/100, "height")
    require((2/sigma).log() < 18, "log range")
    require(13*sigma < arb(1)/1000, "finite relative speed error")
    require(arb(1001)/1000*(P+sigma) < arb(999)/2000/(arb(3)/32).sqrt(),
            "finite multiplier sign")
    require(1/(sigma*(1+t)).sqrt()-2 > 72, "distant multiplier sign")


def mixed_sweep(bits, parts, tol_bits):
    ctx.prec = bits
    data = []
    C = mixed_constant(parts, tol_bits)
    print(f"{bits} bits, subdivisions {parts}, tolerance 2^-{tol_bits}")
    print(f"f_1(1)-g_1(1)/2 in {C.str(24)}")
    data.append(C)
    require(321158 < C*10**5 < 321159, "constant enclosure")
    table = {(8, 1): (-7069, -7068, 5, 1441, 1442, 5),
             (12, 1): (-7068, -7067, 5, 1442, 1443, 5),
             (8, -1): (-855, -854, 12, 542, 543, 12),
             (12, -1): (-129, -128, 16, 852, 853, 17)}
    for exponent in (8, 12):
        t = arb(2)**(-exponent)
        P = arb(3)/2-2*t*t/3+t**3*C
        mixed_bounds(t, P)
        print(f"t=2^-{exponent}, P={P.str(20)}")
        for s, lo, hi in [(1, arb(1)/16, arb(3)/32),
                          (-1, t*t, t*t*(1+t))]:
            first = mixed_integral(s, t, lo, P, parts, tol_bits)
            last = mixed_integral(s, t, hi, P, parts, tol_bits)
            print(f"  side {s:+d}, true weighted areas {first.str(16)}, {last.str(16)}")
            require(first < 0 < last, "trial signs")
            a, b, i, c, d, j = table[exponent, s]
            require(a < first*10**i < b and c < last*10**j < d,
                    "weighted-area enclosure")
            data.extend([first, last])
    return data


def mixed_checks():
    first = mixed_sweep(192, 1, 120)
    second = mixed_sweep(288, 4, 170)
    require(len(first) == len(second) == 9 and all(
        x.overlaps(y) for x, y in zip(first, second)), "inconsistent bounds")
    print("Two fixed split pairs certified. Right repelling, left attracting.")


# A common segment in the two limiting sets


def shared_data(t):
    sigma = t**4
    length = (1/t).log()
    omega = length+sigma*(arb(8)/9-4*length/15)
    P = 3*length/2-2*sigma*omega/5
    require(arb(1)/4096 <= t <= arb(1)/256, "parameters")
    require(5 < omega < 9 and 8 < P < 13 and P-omega > 2, "coefficients")
    require(6*length < 50 and 13*sigma < arb(1)/1000, "comparison")
    require(1001*(P+sigma*omega) < 999/t.sqrt(), "positive right multiplier log")
    require(2*(1/sigma.sqrt()-1) > 720, "negative left multiplier log")
    return sigma, omega, P


def shared_sweep(bits, parts, tol):
    ctx.prec = bits
    values = []
    print(f"{bits} bits, subdivisions {parts}, tolerance 2^-{tol}")
    bounds = {
        (8, 1): [(43186, 43187, 4), (-10787, -10786, 4)],
        (8, -1): [(-15337, -15336, 18), (20530, 20531, 18)],
        (12, 1): [(70903, 70904, 4), (-12094, -12093, 4)],
        (12, -1): [(-15015, -15014, 25), (13052, 13053, 25)],
    }
    for j in (8, 12):
        t = arb(2)**(-j)
        sigma, omega, P = shared_data(t)
        print(f"tau=2^-{j}, P={P.str(19)}, omega={omega.str(19)}")
        for side, turns in [(1, (t*t, t)), (-1, (sigma*t*t, sigma*t.sqrt()))]:
            def weight(q):
                if side == 1:
                    return -P-sigma*omega*q+1/q
                return -P+omega*q-sigma/q

            for Q, row in zip(turns, bounds[j, side], strict=True):
                comparison = weighted_area(side, sigma, Q, weight, parts, tol)
                actual = comparison+arb(0, t**34)
                low, high, scale = row
                require(low*high > 0 and low < actual*10**scale < high,
                        "weighted area outside bounds")
                print(f"  {side:+d}, Q={Q.str(16)}, true weighted area {actual.str(18)}")
                values.append(actual)
            require(side*values[-2] > 0 > side*values[-1], "trial signs")
    return values


def shared_checks():
    first = shared_sweep(192, 1, 120)
    second = shared_sweep(288, 4, 170)
    require(len(first) == len(second) == 8 and all(
        a.overlaps(b) for a, b in zip(first, second)), "inconsistent bounds")
    print("Two fixed split pairs certified. Right repelling, left attracting.")


# Two cycles approaching one finite loop


def finite_loop_area(t, Q, P, parts, tol):
    """Actual sum of the two areas, enclosing the comparison error."""
    length = 1-2*Q

    def integrand(x, analytic):
        theta = x*(arb.pi()/2)
        sn, cs = theta.sin(), theta.cos()
        q = Q+length*sn**2
        W = q-P+t/q
        return arb.pi()*length**2*(sn*cs)**2*W/q.sqrt(analytic=analytic)

    comparison = quadrature(integrand, parts, tol)
    return comparison+arb(0, t**3)


def finite_loop_bounds(t, P):
    """Check the scalar thresholds used with the analytic estimates."""
    require(arb(1)/65536 <= t <= arb(1)/4096, "range")
    require(arb(2)/5 < P < arb(41)/100, "height")
    require((8/(t*t)).log() < 25, "logarithm")
    require(20*t < arb(5)/1000 and 20*t+t**7 < arb(6)/1000, "turns")
    require(32*t.sqrt() < 1, "area comparison")
    pi = arb.pi()
    require(2*(pi/(2*(20*t).sqrt())).asinh() > arb(75)/10,
            "inner lower time integral")
    require(2+pi*(20*t).sqrt() < arb(223)/100, "inner upper integral")
    positive = arb(1001)/1000*(arb(223)/100)*(1+arb(1000)/(5*994))
    negative = arb(999)/1000*(arb(2)/5)*(arb(75)/10)
    require(positive < negative, "inner multiplier")
    require(999*arb(198)/100 > 1001*arb(41)/100*pi, "outer multiplier")


def finite_loop_sweep(bits, parts, tol):
    ctx.prec = bits
    print(f"{bits} bits, subdivisions {parts}, tolerance 2^-{tol}")
    values = []
    # Signed bounds for the table in Appendix C.
    bounds = {
        12: [(20804, 20805, 8), (-29948, -29947, 8),
             (-13484, -13483, 7), (10491, 10492, 7)],
        16: [(13001, 13002, 9), (-18728, -18727, 9),
             (-86331, -86330, 9), (18623, 18624, 8)]
    }
    for exponent in (12, 16):
        t = arb(2)**(-exponent)
        P = arb(2)/5+3*t*(1/t).log()
        finite_loop_bounds(t, P)
        print(f"u=2^-{exponent}, P={P.str(20)}")
        turns = (t*t/8, t*t, 5*t, 20*t)
        for Q, row in zip(turns, bounds[exponent], strict=True):
            estimated = finite_loop_area(t, Q, P, parts, tol)
            low, high, scale = row
            require(low*high > 0 and low < estimated*10**scale < high,
                    "trial bracket or printed area bound")
            print(f"  Q={Q.str(18)}, true weighted area {estimated.str(18)}")
            values.append(estimated)
        a, b, c, d = values[-4:]
        require(a > 0 > b and c < 0 < d, "two sign changes")
    return values


def finite_loop_checks():
    first = finite_loop_sweep(192, 1, 120)
    second = finite_loop_sweep(288, 4, 170)
    require(len(first) == len(second) == 8 and all(
        a.overlaps(b) for a, b in zip(first, second)), "inconsistent bounds")
    print("Two fixed nested pairs certified. Inner attracting, outer repelling.")


# Two zero minima at a fourth-order pole


def fourth_order_polynomial(t):
    """Degree-seven polynomial, with 1/J=8*sqrt(3)/(9*pi)."""
    return (arb(3)/2 + t/8 + t**2/32 + t**3/128 + t**4/512 + 4097*t**5/2048
            + t**6*(8*arb(3).sqrt()/(9*arb.pi()) - arb(32765)/24576)
            + 200713*t**7/294912)


def fourth_order_bounds(t):
    """Check scalar constants used for every Q between t^7 and t^(9/2)."""
    delta, sigma = t**2, t**4
    P, k = fourth_order_polynomial(t), 2-t
    a, b = 4/(k+2), 1/(k+1)
    require(0 < t <= arb(1)/256 and k > arb(199)/100, "parameter range")
    require(arb(149)/100 < P < arb(151)/100, "polynomial range")
    require(1 < a < arb(101)/100 and arb(1)/3 < b < arb(34)/100, "potential range")
    require(2/k < arb(8)/7 and 4**(2/k) < 5, "power range")
    for q in (arb(1), arb(5)/2):
        require(sigma+a*q-b*q*q > arb(1)/3, "concavity lower bound")
    q = arb(7)/2
    require(sigma+a*q-b*q*q < -arb(1)/4, "outer barrier")
    require(128*t**80 / t**8 < sigma/100, "squared speed error")
    require(12*arb(128).sqrt()*t < 1, "true integral error constant")
    require(arb(8).log()/(6*delta) > 72, "inner multiplier sign")
    require((1/(2*t)-2)*arb(2).log()/(2*delta)
            > 4*((2/t).log()+2)/delta + 72, "outer multiplier sign")


def fourth_order_integral(t, Q, root_bits, tol_bits, split):
    """Bound the true sum of the two integrals of W*v dz on the trial arcs."""
    require(t**7 <= Q <= t**4/16, "trial interval")
    approx = comparison_integral(t, Q, t**4, t**5, fourth_order_polynomial(t),
                                 root_bits, tol_bits, split)
    return approx+arb(0, t**37)


def comparison_integral(t, Q, sigma, ratio, P, root_bits, tol_bits, split):
    """Conservative integral with both omitted endpoint tails included."""
    k, theta = 2-t, 2/(2-t)-1
    p = 2/k
    a, b = 4/(k+2), 1/(k+1)

    def potential_factor(q):
        return sigma+a*q-b*q**2

    energy = Q**p * potential_factor(Q)

    def radicand(q):
        return potential_factor(q)-energy*q**(-p)

    lo, hi = arb(5)/2, arb(7)/2
    require(radicand(lo) > 0 and radicand(hi) < 0, "right turn")
    for _ in range(root_bits):
        mid = (lo+hi)/2
        v = radicand(mid)
        if v > 0:
            lo = mid
        elif v < 0:
            hi = mid
        else:
            raise ArithmeticError("insufficient precision for right turn")
    gap = arb(2)**(-root_bits)
    require(hi-lo == gap, "non-dyadic root bracket")

    def integrand(q, analytic):
        # Forward the analyticity flag at both branch cuts. A pole gives
        # a nonfinite ball and prevents a spurious analyticity test.
        qtheta = q.pow(theta, analytic=analytic)
        rad = sigma+a*q-b*q*q-energy/(q*qtheta)
        return p*qtheta*(q+ratio/q-P)*rad.sqrt(analytic=analytic)

    tol = arb(2)**(-tol_bits)
    pts = ([Q+gap, 2*Q, arb(1), lo-gap] if split == 1
           else [Q+gap, 4*Q, 2*sigma, arb(2), lo-gap])
    answer = acb(0)
    for left, right in zip(pts, pts[1:]):
        require(left < right and radicand(left) > 0 and radicand(right) > 0,
                "subinterval endpoints")
        term = acb.integral(integrand, left, right, abs_tol=tol, rel_tol=tol,
                            eval_limit=300000, depth_limit=400, deg_limit=96)
        require(term.is_finite() and term.imag.contains(0), "quadrature")
        answer += term
    # Total omitted length in q is at most 3*gap, abs(integrand) < 32/t^2.
    # Each calling function then supplies its own true-speed comparison.
    error = 96*gap/t**2
    return answer.real + arb(0, error)


def fourth_order_sweep(bits, root_bits, tolerance, split):
    ctx.prec = bits
    print(f"{bits} bits, root width 2^-{root_bits}, tolerance 2^-{tolerance}")
    values = []
    table = {8: [(941, 942, 18), (-139, -138, 19),
                 (-329, -328, 19), (385, 386, 19)],
             12: [(190, 191, 25), (-741, -740, 28),
                  (-113, -112, 27), (314, 315, 27)]}
    for j in (8, 12):
        t = arb(2)**(-j)
        fourth_order_bounds(t)
        print(f"t=2^-{j}, P={fourth_order_polynomial(t).str(22)}")
        # With d>0, B<0. These signs are for N/B. At each match the
        # log multiplier is B times the time integral of W.
        trials = ((9, 1), (10, -1), (12, -1), (14, 1))
        for (twice_exponent, sign), (lo, hi, digits) in zip(trials, table[j]):
            Q = arb(2)**(-(j*twice_exponent//2))
            x = fourth_order_integral(t, Q, root_bits, tolerance, split)
            require(sign*x > 0, "trial sign")
            require(lo < x*10**digits < hi, "weighted-area enclosure")
            values.append(x)
            print(f"  Q=t^({twice_exponent}/2), true integral in {x.str(17)}")
        print("  Inner bracket [t^5,t^(9/2)] repelling. Outer [t^7,t^6] attracting.")
    return values


def fourth_order_checks():
    first = fourth_order_sweep(256, 160, 126, 1)
    second = fourth_order_sweep(352, 224, 176, 2)
    require(len(first) == len(second) == 8 and all(
        x.overlaps(y) for x, y in zip(first, second)), "inconsistent trials")
    print("Two nested hyperbolic cycles certified at each of the two parameters.")


# Second-order and third-order poles


def series_bounds():
    """Use rational numbers only, comparing squares to remove sqrt(6)."""
    terms = [Fraction(comb(2*r, r)**2, 32**r) for r in range(13)]
    sums = (sum(terms), sum(x/(2*r+2) for r, x in enumerate(terms)))
    for total, num, lo in zip(sums, (8, 16), (128, 117)):
        scale = Fraction(num**2, 54)
        require(scale*total**2 > Fraction(lo, 100)**2, "series lower")
        require(scale*(total+Fraction(1, 4096))**2 < Fraction(lo+1, 100)**2,
                "series upper")
    for den, sign in ((8192, 1), (4096, -1), (8, -1), (1, 1)):
        v = Fraction(7 if den == 8 else 1, den)
        lo, hi = (Fraction(128, 100)*v-Fraction(118, 100),
                  Fraction(129, 100)*v-Fraction(117, 100))
        if sign > 0:
            require(lo >= 0 or v*lo**2 < Fraction(1, 64)**2, "positive psi test")
        else:
            require(hi < 0 and v*hi**2 > Fraction(1, 64)**2, "negative psi test")
    print("c4 in (1.28,1.29), c5 in (1.17,1.18). Four signs by rational bounds.")


def zero_pair(t, root_bits, tol_bits, split):
    """Two vanishing minima at pole order two. Include errors at both ends of the q interval."""
    P = arb(3)/2+t/8+t**2/32+(arb(515)/384+8*arb(3).sqrt()/(9*arb.pi()))*t**3
    sigma, ratio = t*t, t**3/2
    k = 2-t
    a, b = 4/(k+2), 1/(k+1)
    require(arb(2)**(-32) <= t <= arb(2)**(-24), "order-two range")
    require(arb(149)/100 < P < arb(151)/100, "order-two height")
    require(arb(199)/100 < k < 2 and 2/k < arb(6)/5, "k, order two")
    require(1 < a < arb(101)/100 and arb(1)/3 < b < arb(34)/100, "potential")
    for q in (arb(1), arb(5)/2):
        require(sigma+a*q-b*q*q > arb(1)/3, "middle barrier")
    q = arb(7)/2
    require(sigma+a*q-b*q*q < -arb(1)/4, "right barrier")
    require(512*t**5 < sigma/100, "speed error relative to sigma")
    require(t.sqrt() < arb(1)/16, "inner maximum")
    require(arb(8).log()/(6*t) > 72, "inner time sign")
    require((1/(4*t.sqrt())-2)*arb(2).log()/(2*t) >
            4*((4/t).log()+2)/t+72, "outer time sign")
    error = 800*t**5*t.sqrt()
    for Q in (sigma*t.sqrt(), t**3/2, t**3*t.sqrt(), t**5):
        value = comparison_integral(t, Q, sigma, ratio, P, root_bits, tol_bits, split)
        yield Q, value+arb(0, error)


def infinity_pair(t, tol_bits, split):
    """Infinite minima at pole order three. Use the compact trigonometric substitution."""
    P = arb(3)/2+4*t*t/3-t**3/64
    require(arb(2)**(-20) <= t <= arb(2)**(-16), "order-three range")
    require(arb(149)/100 < P < arb(151)/100, "order-three height")
    require(3*(1/t).log() < 42, "order-three log range")
    require(8000*t**4 < arb(1)/100, "order-three speed error")
    require(arb(8)/7-P+t*t < -arb(1)/3, "inner weight")
    require((1/t-1)/3 > 72, "inner time sign")
    require(2046*(1-1/arb(2).sqrt())*64/t > 20/t+72, "outer time sign")
    require(10000*t**5 > (24+2*t.sqrt())*(110*t**5+1280*t**10),
            "error coefficient")
    for Q in (t*t, 7*t*t/8, t*t/4096, t*t/8192):
        def weight(q):
            return q-P+t*t/q
        value = weighted_area(-1, t**3, Q, weight, 2*split, tol_bits)
        yield Q, value+arb(0, 10000*t**5)


def pole_sweep(bits, root_bits, tolerance, split):
    ctx.prec = bits
    print(f"{bits} bits, root width 2^-{root_bits}, tolerance 2^-{tolerance}")
    data = []
    trials = [
        (2, 24, [(468, 469, 27), (-429, -428, 31), (-946, -945, 31), (628, 629, 31)]),
        (2, 32, [(214, 215, 35), (-121, -120, 40), (-262, -260, 40), (227, 229, 40)]),
        (3, 16, [(914, 917, 18), (-227, -224, 18), (-174, -171, 19), (225, 229, 19)]),
        (3, 20, [(223, 224, 21), (-551, -550, 22), (-478, -477, 23), (474, 475, 23)])]
    for n, j, table in trials:
        t = arb(2)**(-j)
        print(f"  n={n}, t=2^-{j}")
        points = list(zero_pair(t, root_bits, tolerance, split) if n == 2
                      else infinity_pair(t, tolerance, split))
        require(len(points) == 4, "trial count")
        for (Q, value), sign, (lo, hi, digits) in zip(points, (1, -1, -1, 1), table):
            print(f"   Q={Q.str(12)}, true weighted area in {value.str(16)}")
            require(sign*value > 0, "turn sign")
            require(lo < value*10**digits < hi, "weighted-area enclosure")
            data.append(value)
    return data


def pole_checks():
    series_bounds()
    first = pole_sweep(352, 250, 175, 1)
    second = pole_sweep(448, 304, 224, 2)
    require(len(first) == len(second) == 16 and all(
        x.overlaps(y) for x, y in zip(first, second)), "inconsistent bounds")
    print("Four fixed fields certified with two nested cycles. Inner repelling, outer attracting.")


def main():
    requested = sys.argv[1:] or ["algebra", "returns", "integrals"]
    jobs = {
        "algebra": (algebra,),
        "returns": (return_map_checks, split_checks, line_checks),
        "integrals": (mixed_checks, shared_checks, finite_loop_checks,
                      fourth_order_checks, pole_checks),
    }
    if set(requested)-jobs.keys():
        raise SystemExit("Usage: python3 two-saddle-checks.txt [algebra] [returns] [integrals]")
    print("Python", sys.version.split()[0], "SymPy", sp.__version__,
          "python-flint", flint.__version__)
    for name in requested:
        print("\n"+name.upper())
        for job in jobs[name]:
            job()
    if {"returns", "integrals"}.issubset(requested):
        print("Passed both sweeps for 20 fields, 40 cycles and five threshold brackets.")


if __name__ == "__main__":
    main()
