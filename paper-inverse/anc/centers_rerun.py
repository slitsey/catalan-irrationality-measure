"""Appendix A.4 and Theorem 13: independent reproduction in 256-bit ball arithmetic
(python-flint arb/acb).

Written independently of centers.py.  Uses Lanford's table through
degree 24 with error 5.501e-13 and computes the centers of levels 1 to 40
and the limit afresh by Newton's method (16 steps, 90 for the limit), each
certified by a Rouche comparison.  Repeats: the multiplier bounds, the
separation table and scaled logarithms, the ratio rectangles (N5) with the
integer test, the period facts, the 39 Stern-Brocot denominator tests, the
phase and cubic bounds (N3) with the radius and curvature bounds, and the
log-concavity margins (one-hole coefficients for N <= 5, ratio 1.05 for
6 <= N <= 20, ratio 1.03 for the tail triples).

Run:  python centers_rerun.py
If python-flint is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True
from decimal import Decimal
import itertools
import math
from flint import acb, acb_poly, arb, ctx

ctx.prec = 256
TABLE = """
1 -1.527632997036301454035890310240 .104815194787303733216742613801
.026705670525193354032652094944 -.003527409660908709170234190769
.000081600966547531745172190486 .000025285084233963536176262552
-2.5563171662784938463532541e-6 -9.6512715508912032163725768e-8
2.8193463974504091370756629e-8 -2.77305116079901172437e-10
-3.02842702213056632983e-10 2.67058928074807555396e-11
9.96229164102848231059e-13 -3.62420298290415608455e-13
2.17965774482707047701e-14 1.52923289948096260560e-15
-3.184728789952775e-16 1.134672106211871e-17 1.881676056825439e-18
-2.275612564632121e-19 -9.822447629421762e-22 2.064129756004508e-21
-1.249320059243689e-22 -1.0770612046e-23
""".split()
EPS = arb("5.501e-13")


def box(z, radius):
    return z + acb(arb(0, radius), arb(0, radius))


def f_value(poly, z, derivative=0):
    """Cauchy's estimate on the radius 1.8 disk."""
    margin = arb("1.8") - abs(z)
    assert margin > 0
    return box(poly(z), math.factorial(derivative) * EPS / margin**derivative)


def newton(poly, guess, target):
    dp = poly.derivative()
    for _ in range(16):
        guess = (guess - (poly(guess) - target) / dp(guess)).mid()
    return guess


def physical_checks():
    f = acb_poly([acb(s) for s in TABLE])
    df, ddf = f.derivative(), f.derivative().derivative()
    q0 = f(1)
    q = f_value(f, acb(1)).real
    Q = q**2
    T = q0**2 * f**2
    dT = T.derivative()
    previous, previous_error = acb(0), arb(0)
    centers, disks = [], []
    for j in range(1, 41):
        target = previous.conjugate()
        if j == 1:
            z = newton(f, acb(".7"), 0)
        else:
            if j == 2:
                guess = acb("-.7")
            elif j == 3:
                guess = acb(".5", "-1.4")
            else:
                guess = previous
            z = newton(T, guess, target)
        radius = arb("1e-12" if j == 1 else "1e-11" if j == 2 else "2e-11")
        error = EPS if j == 1 else arb("5e-12" if j <= 3 else "8e-12")
        poly = f if j == 1 else T
        assert abs(poly(z) - target) < arb("1e-60")
        assert abs(poly.derivative()(z)) * radius > error + previous_error + 3 * radius**2
        assert abs(z) + radius < arb("1.69")
        assert abs(f(box(z, radius))) < arb("2.2" if j <= 3 else "3.3")
        centers.append(acb(arb(z.real, radius)) if j <= 2 else box(z, radius))
        disks.append((z, radius))
        previous, previous_error = z, radius

    beta = acb("-.614", "-1.569")
    for _ in range(90):
        beta = newton(T, beta, beta.conjugate())
    radius = arb("2e-11")
    assert abs(T(beta) - beta.conjugate()) + arb("8e-12") + radius + 3*radius**2 < abs(dT(beta))*radius
    beta = box(beta, radius)
    kappa = abs(2 * Q * f_value(f, beta) * f_value(df, beta, 1))**2
    assert arb("3.8717") < kappa < arb("3.8719")

    w = [None] + centers
    theta = [None] + [z.arg() + arb(0, (r/(abs(z)-r)).upper())
                      for z, r in disks]
    s = [None] + [(z/beta).log() if j >= 3 else None
                  for j, z in enumerate(centers, 1)]
    p = [None] + [(abs(beta) / abs(z)).log() for z in centers]
    sigma = [None] * 4 + [abs(theta[j] - theta[j-1]) for j in range(4, 41)]
    assert min(abs(p[i] - p[j]).lower() for i, j in itertools.combinations(range(1, 16), 2)) > arb(".000021")
    for j in range(16, 20):
        assert min(abs(p[i] - p[j]).lower() for i in range(1, j)) > arb(".02") * sigma[j]
        assert sigma[j] < sigma[j-1]
    assert arb("2.30e-6") < p[17] < arb("2.32e-6")
    assert all(p[j] > arb("8.8e-6") for j in range(1, 19) if j != 17)
    for j, real, real_err, imag, imag_err in (
        (19, ".597", ".003", "15.197", ".003"),
        (20, "2.827", ".002", "-7.194", ".002"),
    ):
        err = arb("3.5") * abs(s[j])**2
        assert abs(-s[j].real * 10**6 - arb(real)) + err * 10**6 < arb(real_err)
        assert abs(s[j].imag * 10**6 - arb(imag)) + err * 10**6 < arb(imag_err)

    endpoints = {0: ("1.9224", "1.9229", "3.87146", "3.87208"),
                 1: ("2.01358", "2.01394", "3.87147", "3.87206")}
    for j in range(16, 25):
        a, b, c, d = map(arb, endpoints[j % 2])
        differences = sigma[j-2:j+1]
        if j >= 23:
            values = {i: theta[i] + arb(0, (arb("3.5") * abs(s[i])**2).upper())
                      for i in range(j-3, j+1)}
            differences = [abs(values[i] - values[i-1]) for i in range(j-2, j+1)]
        x, y, z = differences
        assert a < y/z < b and c < x/z < d, (j, y/z, x/z)
        if j >= 23:
            coarse = {i: (disks[i-1][0]/beta.mid()).log().imag
                      + arb(0, (arb("2.5e-11")+arb("3.5")*abs(s[i])**2).upper())
                      for i in range(j-3, j+1)}
            x0, y0, z0 = [abs(coarse[i]-coarse[i-1]) for i in range(j-2, j+1)]
            assert a < y0/z0 < b and c < x0/z0 < d, (j, y0/z0, x0/z0)
    for values in endpoints.values():
        a, b, c, d = [int(Decimal(v) * 100000) for v in values]
        assert all((m*a+99999)//100000 > (m*b)//100000
                   or (m*c+99999)//100000 > (m*d)//100000 for m in range(1, 201))
    pi = arb.pi()
    assert math.gcd(43903, 110628) == 1
    assert abs(-theta[3]/pi - arb(43903)/110628) < arb("8.3e-12")
    for k in range(1, 10):
        x = 110628*k*theta[4]/pi
        assert abs(x - (x.mid() + arb(".5")).floor()) > arb(".001")
    angle_intervals = [-theta[j]/pi for j in range(3, 41)]
    angle_intervals.append(-(beta.arg() + arb(0, "6e-12"))/pi)
    for interval in angle_intervals:
        left, right = (0, 1), (1, 1)
        while left[1]+right[1] <= 100000:
            m = left[0]+right[0], left[1]+right[1]
            mid = arb(m[0])/m[1]
            if interval < mid:
                right = m
            else:
                assert interval > mid
                left = m
        assert right[0]*left[1] - left[0]*right[1] == 1
    print("Arb centers, scaled tails, angular periods, and 39 denominator tests passed")

    H = acb(1)
    C = f_value(ddf, w[1], 2)/f_value(df, w[1], 1)
    phase_min, cubic_min = arb(1), arb(100)
    S = lambda z: f_value(f, Q*z)**2
    r = [None] + [abs(z)/Q for z in centers]
    assert 4 < r[2] < r[1] < arb("4.4")
    assert (r[1]/r[2]).log() > arb(".013")
    for j in range(2, 21):
        f0, f1, f2 = (f_value(poly, w[j], k) for k, poly in enumerate((f, df, ddf)))
        first, second = 2*Q*f0*f1, 2*Q*(f1**2+f0*f2)
        assert 1 < abs(first) < 3
        H = H.conjugate()*first**2
        C = second/first + first*C.conjugate()
        if j >= 3:
            assert 8 < r[j] < 11
            phase = abs((H*w[j]**2).imag)/abs(H*w[j]**2)
            cubic = abs((w[j]*C).imag)
            assert phase > arb(".64") and cubic > arb("1.5")
            phase_min = min(phase_min, phase.lower())
            cubic_min = min(cubic_min, cubic.lower())
        if j in (19, 20):
            assert abs(C) > 10000 and cubic > arb(".3")*abs(w[j]*C)
    for t in [*w[2:20], beta]:
        child = S(t)
        assert abs(child) < arb("1.62")
        assert abs(S(child)-arb(".5")) < arb(".6")
        for z in (t, child):
            assert abs(Q*z-arb(".5")) < 1
            assert abs(2*f_value(df, S(z), 1)*f_value(f, Q*z)) < 20
            assert abs(f_value(f, z)-2*z*f_value(df, z, 1)) < 20
    print("Arb phase and cubic lower bounds:", phase_min, cubic_min)

    G = acb_poly([-w[2], 1])
    for j in range(3, 21):
        G *= acb_poly([abs(w[j])**2, -2*w[j].real, 1])
        if j <= 5:
            D = acb_poly([-w[1], 1])*G
            assert all(abs(value) > arb(".4") for value in D)
        else:
            strict_concavity(G, "1.05")
    envelope = box(beta.mid(), arb(".00005"))
    factor = acb_poly([abs(envelope)**2, -2*envelope.real, 1])
    strict_concavity(factor**3, "1.03")
    print("Arb one-hole coefficient tests and independent triple envelope passed")


def strict_concavity(coefficients, margin):
    assert all(c.real > 0 for c in coefficients)
    assert all(coefficients[i].real**2 > arb(margin)*coefficients[i-1].real*coefficients[i+1].real
               for i in range(1, len(coefficients)-1))


if __name__ == "__main__":
    physical_checks()
