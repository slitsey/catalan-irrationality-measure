"""Theorem 8 (Subsection 4.3 of the paper): independent recheck in ball
arithmetic (256 bits) of the angle bounds, the coefficient tail, the rounded
recursion, the Graeffe norms and the two isolating disks.

Run: python -I lubinsky_ball.py > lubinsky_ball.out
"""
from fractions import Fraction as Q
from math import ceil, isqrt
import os
import sys

_libs = os.environ.get("ANC_PYLIBS")
if _libs:
    sys.path.insert(0, _libs)

from flint import acb, acb_poly, arb, ctx

ctx.prec = 256


def multiply(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def norm2(a):
    return a[0] ** 2 + a[1] ** 2


def ball(number):
    return arb(number.numerator) / number.denominator


def lubinsky():
    """Exact Gaussian rational rounding and Graeffe, with ball bounds on q."""
    r, s = Q(46, 100), Q(9, 10)
    theta = 2 / (99 + arb(5).sqrt())
    q = acb(0, 2 * arb.pi() * theta).exp()
    w = Q(9923058351781826, 10**16), Q(1238108616855953, 10**16)
    assert abs(q - acb(*map(ball, w))) < arb("2e-16")
    assert 49 * theta < arb(".97")
    series_bound = (
        Q("9.1") * Q("1.31") + 13 * s**13 / (13**2 * (1 - s))
        + s**26 / (3 * (1 - s)) + 13 * s**50 / (1 - s)
    )
    assert sum(s**j / j**2 for j in range(1, 81)) + s**81 / (81**2 * (1 - s)) < Q("1.31")
    assert series_bound < 14
    tail = arb(14).exp() * ball((r / s)**41 / (1 - r / s))
    assert tail < arb("4e-6")

    base = 10**12
    powers = [(Q(1), Q(0))]
    for _ in range(80):
        powers.append(multiply(powers[-1], w))
    gaussian = [(base, 0)]
    for j in range(1, 41):
        den = 1 - powers[j][0], -powers[j][1]
        quotient = multiply(multiply(gaussian[-1], powers[2*j-1]), (den[0], -den[1]))
        gaussian.append(tuple((r * c / norm2(den) + Q(1, 2)) // 1 for c in quotient))
    assert max(map(norm2, gaussian)) < 100 * base**2
    p = acb_poly([acb(*c) / base / ball(r)**j for j, c in enumerate(gaussian)])
    err = arb(0)
    err_sum = arb(0)
    for j in range(1, 41):
        denom = abs(1 - q**j)
        assert denom > arb(".12" if j < 4 else ".46")
        curr, prev = (acb(*gaussian[k]) / base for k in (j, j-1))
        residual = abs((1 - q**j) * curr - ball(r) * q**(2*j-1) * prev)
        assert residual < arb("3e-12")
        err = (residual + ball(r) * err) / denom
        err_sum += err
    assert err_sum + tail < arb("1e-5")
    p2 = sum(j*(j-1)*abs(p[j])*arb(".409")**(j-2) for j in range(2, 41))
    assert p2 < 2000
    for u, v in [(-299076, 145052), (-269527, 306036)]:
        c = acb(u, v) / 10**6
        assert abs(p(c)) < arb("1e-5") and abs(p.derivative()(c)) > arb("1.3")
        assert abs(c) + arb(".0005") < arb(".409")
    err = Q(1, 10**5)
    for iteration, limit in enumerate([42, 13, 15, 68, 2170]):
        l1 = Q(sum(1 + isqrt(norm2(c)) for c in gaussian), base)
        assert l1 < limit
        if iteration == 4:
            assert norm2(gaussian[2]) > (1290 * base)**2
            break
        row = [(0, 0) for _ in gaussian]
        for i, a in enumerate(gaussian):
            for j in range(i % 2, len(gaussian), 2):
                pr, pi = multiply(a, gaussian[j])
                index = (i+j)//2
                row[index] = row[index][0] + (-1)**i * pr, row[index][1] + (-1)**i * pi
        gaussian, base = row, base**2
        err *= 2 * l1 + err
    assert err < 100
    print("Lubinsky", "analytic log bound", float(series_bound), "Graeffe error", float(err), flush=True)


if __name__ == "__main__":
    lubinsky()
