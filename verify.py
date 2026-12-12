"""核对 proof.md 中的代数恒等式和一个固定二次场的三个截面位移。

运行 python3 verify.py。需要 sympy 和 python-flint。
一般局部循环性定理的证明不依赖此程序。
"""
from flint import arb, ctx
import sympy as sp


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def verify_identities():
    x, y, a, b, c, d, e, w, m, j = sp.symbols("x y a b c d e w m j")
    p = d * (1 - y**2) + x * (a + (2 + w) * y)
    q = 1 - y**2 + b*x + c*x**2 + e*x*y
    hd = x * (y**2 - 1 - b*x/2 - c*x**2/3) + d * (y - y**3/3)
    ham = {a: 0, e: 0, w: 0}
    rev = {a: 0, e: 0, d: 0}
    r = sp.Symbol("r", positive=True)
    t, gap = sp.symbols("t gap", positive=True)
    u = t + gap
    jac = sp.Matrix([p, q]).jacobian([x, y])
    upper = jac.subs({x: 0, y: 1})
    lower = -jac.subs({x: 0, y: -1})  # 下路用逆时间
    qp = -upper.trace() / upper[0, 0]  # 只用于 d = 0 时的三角矩阵
    qm = -lower.trace() / lower[0, 0]
    tests = {
        "shear": (p + j*x**2).subs(y, y-m*x).expand().coeff(x, 2)
                 - (j - (2+w)*m - d*m**2),
        "divergence": jac.trace() - (a + w*y + e*x),
        "Hamilton x": p.subs(ham) - hd.diff(y),
        "Hamilton y": q.subs(ham) + hd.diff(x),
        "input gap": -hd.subs({x: 0, y: 1}) + hd.subs({x: 0, y: -1}) + 4*d/3,
        "reverse x": (p + p.subs(y, -y)).subs(rev),
        "reverse y": (q - q.subs(y, -y)).subs(rev),
        "upper trace": upper.trace() - a - w,
        "lower trace": lower.trace() + a - w,
        "upper triangular condition": upper[0, 1].subs(d, 0),
        "lower triangular condition": lower[0, 1].subs(d, 0),
        "exponent difference": qp - qm + 4*a / ((2+w)**2 - a**2),
        "log derivative": t * sp.diff(r*sp.log(u) + j*sp.log(t/u), t)
                          - r*t/u - j*gap/u,
        "shifted remainder": t * (2/sp.sqrt(t) - 2/sp.sqrt(u))
                             - 2*sp.sqrt(t)*(1 - sp.sqrt(t/u)),
        "equilibrium identity": (p + r*q).subs({d: -r, a: r, w: -3*r, b: 0, c: -3})
                                - x*(r + (2-3*r+r*e)*y - 3*r*x),
    }
    for name, expression in tests.items():
        require(sp.simplify(expression) == 0, name)
    print(f"{len(tests)} symbolic identities verified")


# 区间样本。所有系数、时间、初值均由整数经球算术构造。
ctx.prec = 192
ONE = arb(1)
EPS = ONE / 32
E = -313 * ONE / 5000
B = 2 - 3*EPS
STEP = ONE / 32
BOX_RADIUS = ONE / 4
ORDER = 36


def field(x, y):
    return EPS*(x + y*y - 1) + B*x*y, 1 - y*y - 3*x*x + E*x*y


def coefficients(x, y, direction, degree):
    """局部解的 Taylor 系数，已除以阶乘。输入可以是整个盒子。"""
    xs, ys = [x], [y]
    for k in range(degree):
        xx = sum(xs[i]*xs[k-i] for i in range(k+1))
        xy = sum(xs[i]*ys[k-i] for i in range(k+1))
        yy = sum(ys[i]*ys[k-i] for i in range(k+1))
        g = int(k == 0) - yy
        xs.append(direction * (EPS*(xs[k] - g) + B*xy) / (k+1))
        ys.append(direction * (g - 3*xx + E*xy) / (k+1))
    return xs, ys


def evaluate(coeff, time):
    value = coeff[-1]
    for item in reversed(coeff[:-1]):
        value = value*time + item
    return value


def enclose_step(x, y, direction):
    radius = arb(0, BOX_RADIUS)
    box_x, box_y = x + radius, y + radius
    dx, dy = field(box_x, box_y)
    require(abs(dx)*STEP < BOX_RADIUS and abs(dy)*STEP < BOX_RADIUS,
            "unverified step enclosure")
    xs, ys = coefficients(x, y, direction, ORDER-1)
    rx, ry = coefficients(box_x, box_y, direction, ORDER)
    # Lagrange 余项覆盖整个时间步内的中间点。
    xs.append(rx[ORDER])
    ys.append(ry[ORDER])
    return xs, ys


def first_hit(x, direction):
    """从 (x,0) 沿指定时间方向出发，返回首次再遇 y=0 时的横坐标包围。"""
    y = arb(0)
    time_interval = arb(0).union(STEP)
    for index in range(600):
        xs, ys = enclose_step(x, y, direction)
        x_range = evaluate(xs, time_interval)
        y_range = evaluate(ys, time_interval)
        require(x_range > 0, "x is not certified positive")
        require(x_range < ONE/2 or x_range > 7*ONE/10 or abs(y_range) > ONE/8,
                "possible overlap with equilibrium box")
        x, y = evaluate(xs, STEP), evaluate(ys, STEP)
        # 无论时间方向如何，direction*y 关于行进时间的导数都等于 Q。
        _, q_range = field(x_range, y_range)
        if index == 0:
            require(q_range > 0 and direction*y > 0, "uncertain initial crossing")
            continue
        if direction*y_range > 0:
            continue
        require(q_range < 0, "uncertain crossing direction")
        if direction*y > 0:
            continue
        require(direction*y < 0, "uncertain end of event step")
        lo, hi = arb(0), STEP
        for _ in range(60):
            mid = (lo + hi)/2
            value = direction * evaluate(ys, mid)
            if value > 0:
                lo = mid
            elif value < 0:
                hi = mid
            else:
                raise ArithmeticError("indeterminate bisection test")
        hit = evaluate(xs, lo.union(hi))
        require(hit > 9*ONE/10 and hit < 1, "exit outside section")
        return hit
    raise ArithmeticError("missing exit")


def verify_sample():
    def k(x):
        return x - x**3

    previous = None
    for n, sign in ((48, 1), (40, -1), (16, 1)):
        upper = first_hit(ONE/n, 1)
        lower = first_hit(ONE/n, -1)
        if previous is not None:
            require(upper < previous[0] and lower < previous[1], "exit order")
        previous = upper, lower
        gap = k(upper) - k(lower)
        require(sign*gap > 0 and gap.rad() < ONE/10**19, "displacement")
        print(f"1/{n}  upper {upper}  lower {lower}\n      displacement {gap}")


if __name__ == "__main__":
    verify_identities()
    verify_sample()
