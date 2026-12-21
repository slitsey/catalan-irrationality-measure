"""Theorem 5 (Subsection 3.7 of the paper): ball-arithmetic check of the coefficient
table, the five Rouche disks, the Taylor sums and the product bounds.

Run: python -I r5_ball.py > r5_ball.out
"""
from math import comb
import os
import sys

_libs = os.environ.get("ANC_PYLIBS")
if _libs:
    sys.path.insert(0, _libs)

from flint import acb, acb_poly, arb, ctx

ctx.prec = 256
PI = arb.pi()
I = acb(0, 1)
RADIUS = arb(17) / 20
OMEGA = acb(arb(3).sqrt(), 1) / 2
Q = (2 * PI * I * (arb(1) / 12 + arb(2).sqrt() / 10**14)).exp()
CENTERS = [
    acb(x, y) / 10**6
    for x, y in [
        (-222129, -459697), (37479, 509174), (756430, 286771),
        (511702, -626566), (1465555, -392694),
    ]
]


def show(value, digits=12):
    return value.str(digits, radius=False)


def column(phase, initial):
    top, bottom = map(acb_poly, initial)
    for j in range(12, 0, -1):
        top, bottom = top + acb_poly([0, phase**j]) * bottom, top
    return top, bottom


def abs1(z):
    return abs(z.real) + abs(z.imag)


def certificate():
    a, c = column(OMEGA, ([1], [0]))
    b, d = column(OMEGA, ([0], [1]))
    assert a.degree() == 6 and c.degree() == 5
    assert all((a+d)[k].contains(acb(int(k == 0))) for k in range(7))
    expected_a = [1, -1, 1+arb(3).sqrt(), -3-2*arb(3).sqrt(),
                  5+3*arb(3).sqrt(), -4-2*arb(3).sqrt(), 1]
    s = arb(3).sqrt()
    expected_2c = [acb(2), acb(-2-s, -1), acb(3+3*s, 3+s),
                  acb(-6-4*s, -6-4*s), acb(5+3*s, 9+5*s),
                  acb(-2, -4-2*s)]
    assert all(a[k].overlaps(acb(v)) for k, v in enumerate(expected_a))
    assert all((2*c[k]).overlaps(v) for k, v in enumerate(expected_2c))
    second = sum(comb(k, 2)*abs1(c[k])*(arb(8)/5)**(k-2) for k in range(2, 6))
    first = sum(k*abs1(a[k]) for k in range(1, 7))
    assert second < 500 and first < 110
    print("Taylor bounds", show(second), show(first))
    delta = arb(1)/1000
    ranges = [(".50", ".52"), (".50", ".52"), (".80", ".81"),
              (".80", ".81"), ("1.51", "1.53")]
    residual_components = [(2, 1), (4, 2), (2, 1), (1, 1), (4, 3)]
    for k, z in enumerate(CENTERS):
        cv, cp = c(z), c.derivative()(z)
        derivative = [cp.real, cp.real, cp.imag, -cp.imag, -cp.real][k]
        assert derivative > [6, 5, 2, 3, 10][k]
        assert abs1(cv) < arb("1e-5")
        re_bound, im_bound = residual_components[k]
        assert abs(cv.real) * 10**6 < re_bound
        assert abs(cv.imag) * 10**6 < im_bound
        lo, hi = map(arb, ranges[k])
        assert abs(z) > lo+delta and abs(z) < hi-delta
        assert all(abs(z-w) > 2*delta for w in CENTERS[:k])
        if k < 4:
            assert (a(z).real > arb(".95")) if k in (1, 2) else (a(z).real < arb(".05"))
        print("disk", k+1, "1e5 residual", show(10**5*abs1(cv)),
              "derivative component", show(derivative), "Re A", show(a(z).real))
    assert abs(c[5]) > 3
    assert 3*arb(".33")**2*arb(".04")**2*arb(".66") > arb(".0003")
    assert sum(abs(a[k]) for k in range(7)) < 31
    assert sum(abs(c[k]) for k in range(6)) < 50
    assert sum(abs(b[k]) for k in range(7)) < 144
    assert sum(abs(d[k]) for k in range(7)) < 32
    assert arb(".039")*arb(".288") < arb(".508")*arb(".755")
    assert (1-4*RADIUS**12).sqrt() > arb(".64")
    assert RADIUS**12/arb(".82") < arb(".18")
    assert 78*610*7*arb("1e-12") < arb(".34e-6")
    assert 4000*12*7*arb("1e-12")/arb(".64") < arb(".6e-6")
    print("PASS periodic coefficient, contour and gap checks")
    return a, c


if __name__ == "__main__":
    certificate()
