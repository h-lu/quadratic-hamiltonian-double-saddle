"""Arb certificate for two hyperbolic cycles of one rational quadratic field.

Run python3 verify_hyperbolic.py alongside verify.py.  All comparisons use
outward-rounded balls.  The estimates in two-cycles.tex are independent
of this fixed sample.
"""
from flint import arb, ctx
import verify as model

# Use the same ODE, coefficient balls, Taylor enclosures and step as in verify.py.
require = model.require
evaluate = model.evaluate


def integral_of_divergence(xs, ys, t):
    """Enclose the integral of div Z along an arc parameterized in either time.

    xs, ys include a final remainder coefficient valid on the full time step.
    The time of integration is nonnegative even for the backward trajectory.
    """
    density = [model.E * x - 3 * model.EPS * y for x, y in zip(xs, ys)]
    density[0] += model.EPS
    primitive = [arb(0)] + [c / (i + 1) for i, c in enumerate(density)]
    return evaluate(primitive, t)


def first_hit_and_integral(x, direction, bisections):
    """Prove the same first crossing for every initial point in the ball x."""
    y = arb(0)
    total = arb(0)
    step = model.STEP
    step_times = arb(0).union(step)
    for index in range(600):
        xs, ys = model.enclose_step(x, y, direction)
        x_range = evaluate(xs, step_times)
        y_range = evaluate(ys, step_times)
        require(x_range > 0, "unexpected contact with x=0")
        x = evaluate(xs, step)
        y = evaluate(ys, step)
        _, q = model.field(x_range, y_range)
        # For either direction the derivative of direction * y is Q.
        if index == 0:
            require(q > 0 and direction * y > 0, "entrance not transverse")
        elif not (direction * y_range > 0):
            require(q < 0, "return may not be monotone")
            if not (direction * y > 0):
                require(direction * y < 0, "event step does not bracket all returns")
                lo, hi = arb(0), step
                for _ in range(bisections):
                    mid = (lo + hi) / 2
                    sign_test = direction * evaluate(ys, mid)
                    if sign_test > 0:
                        lo = mid
                    elif sign_test < 0:
                        hi = mid
                    else:
                        # The bracket already encloses all crossing times.
                        break
                times = lo.union(hi)
                hit = evaluate(xs, times)
                require(hit > arb(9) / 10 and hit < 1, "return off the exit section")
                return hit, total + integral_of_divergence(xs, ys, times)
        total += integral_of_divergence(xs, ys, step)
    raise ArithmeticError("no return proved")


def displacement_and_log(x):
    top, upper = first_hit_and_integral(x, 1, 64)
    bottom, lower = first_hit_and_integral(x, -1, 64)
    # k(x) = x - x^3 is strictly decreasing on the exit section.
    displacement = (top - top**3) - (bottom - bottom**3)
    # On a closed orbit, forward time reverses the backward arc.
    # Both integrands were div Z, so the two integrals are added.
    return displacement, upper + lower


def check_bracket(left_num, right_num, sign):
    left = arb(left_num) / 10**12
    right = arb(right_num) / 10**12
    require(left > 0 and right < arb(1) / 10 and left < right, "bad section")
    dl, _ = displacement_and_log(left)
    dr, _ = displacement_and_log(right)
    require(sign * dl < 0 and sign * dr > 0, "unproved sign change")
    _, logarithm = displacement_and_log(left.union(right))
    require(sign * logarithm > 0, "hyperbolicity not certified")
    print(f"[{left_num}, {right_num}] / 10^12")
    print(f"  displacement at left   {dl}")
    print(f"  displacement at right  {dr}")
    print(f"  log multiplier         {logarithm}")
    print(f"  multiplier             {logarithm.exp()}")
    return dl, dr, logarithm, logarithm.exp()


def certificate():
    print(f"Precision {ctx.prec} bits, step {model.STEP}, order {model.ORDER}")
    outer = check_bracket(21113374740, 21113374742, -1)
    inner = check_bracket(38355940204, 38355940206, 1)
    return outer + inner


if __name__ == "__main__":
    first = certificate()
    # Rebuild coefficient balls at higher precision, then halve the step.
    ctx.prec = 248
    model.ONE = arb(1)
    model.EPS = model.ONE / 32
    model.E = -313 * model.ONE / 5000
    model.B = 2 - 3 * model.EPS
    model.STEP = model.ONE / 64
    model.ORDER = 40
    second = certificate()
    require(all(a.overlaps(b) for a, b in zip(first, second)), "inconsistent enclosures")
    print("Both runs certify two distinct hyperbolic periodic orbits.")

