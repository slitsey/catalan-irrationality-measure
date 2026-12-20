"""Appendices A.2 and A.3: independent reproduction in 224-bit ball arithmetic and exact
rational arithmetic (python-flint).

Written independently of sites_rational.py and sites_census.py.  Uses
Lanford's table through degree 24 with error 7e-13 and new Newton iterates
for the centers, each certified by a strict Rouche comparison.

  sites:    center disks of levels 1 to 4;
  g4:       the bounds (G4), (C5) and the substitutions used for (C6);
  velocity: the curvature moduli |h_1|, ..., |h_4|, the first log gap, the
            slopes S_*'(Y_i), and the six coefficients (J1);
  inverse:  (Dinv) by exact rational elimination (inverse norm < 6.758, low
            tail < .001, high tail < .024);
  census:   (sine1000) and (census) over all 24,650 pairs, both infinite
            parity tails.

Run:  python sites_rerun.py g4 velocity inverse census
If python-flint is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True
from math import factorial
from flint import acb, acb_poly, arb, ctx, fmpq, fmpq_mat, fmpq_poly

ctx.prec = 224
# Lanford's table through degree 24, in ascending order.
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
P = acb_poly([acb(s) for s in TABLE])
ERROR = arb("7e-13")
q = arb(P(1).real, ERROR)
Q = q**2


def sites():
    trials = [acb(".69283521707339"), acb("-.68321842108057"),
              acb(".47896955197994", "-1.42598281635614"),
              acb("-.95", "-1.06")]
    radii = [arb("1e-12"), arb("1e-11"), arb("2e-11"), arb("2e-11")]
    result = []
    target, previous_radius = acb(0), arb(0)
    for index, (w, rho) in enumerate(zip(trials, radii)):
        polynomial = P if index == 0 else P(1)**2 * P**2
        derivative = polynomial.derivative()
        for _ in range(10):
            w = (w - (polynomial(w) - target) / derivative(w)).mid()
        residual = abs(polynomial(w) - target)
        model_error = ERROR if index == 0 else arb("5e-12" if index < 3 else "8e-12")
        assert residual + previous_radius + model_error + 3*rho**2 < abs(derivative(w))*rho
        assert abs(w) + rho < arb("1.69")
        expected_sign = (1, -1, 1, -1)[index]
        assert expected_sign*w.real > 0
        if index >= 2:
            assert w.imag < 0
        result.append(acb(arb(w.real, rho), arb(w.imag, rho) if index >= 2 else 0))
        target, previous_radius = w.conjugate(), rho
    return result


def f_coefficient(center, order):
    error = ERROR/(arb("1.8")-abs(center))**order
    value = P
    for _ in range(order):
        value = value.derivative()
    value = value(center)/factorial(order)
    return acb(arb(value.real, error), arb(value.imag, error))


def compose(coefficients, variable, length):
    result = acb_poly()
    for coefficient in reversed(coefficients):
        result = (result * variable).truncate(length) + acb_poly([coefficient])
    return result


def velocity_and_log(points):
    u, v, z, d = points
    derivatives = [2*Q*f_coefficient(w, 0)*f_coefficient(w, 1) for w in points]
    h = [2*f_coefficient(acb(0), 1)*Q**2*f_coefficient(u, 1)**2]
    for slope in derivatives[1:]:
        h.append(h[-1].conjugate()*slope**2/q)
    log_gap = (abs(u)/abs(v)).log()
    assert arb(".03") < abs(h[0]) < 1
    assert abs(h[1]) > arb(".06")
    assert log_gap > arb(".013")
    assert all(1 < abs(slope) < 3 for slope in derivatives[1:])
    print("absolute curvatures:", *(abs(coef) for coef in h), flush=True)
    print("reciprocal curvatures:", 1/abs(h[0]), 1/abs(h[1]), flush=True)
    print("log gap:", log_gap, "1/|q|:", 1/abs(q), flush=True)
    print("slopes:", *derivatives[1:], flush=True)

    increment = acb_poly([0]+[z/factorial(j) for j in range(1, 9)])
    for w in (z, v, u):
        f = acb_poly([f_coefficient(w, j) for j in range(9)])
        return_jet = (Q*f**2).truncate(9)
        increment = compose([0]+[return_jet[j] for j in range(1, 9)], increment, 9)
    H = compose([0]+[f_coefficient(acb(0), j) for j in range(1, 9)], increment * (1/Q), 9)
    assert abs(H[2]) > 0
    series = acb_poly([1]+[H[j+2]/H[2] for j in range(1, 7)])
    dlog = (series.derivative()*compose([1,-1,1,-1,1,-1],series-1,6)).truncate(6)
    coefficients = [dlog[j-1]/j for j in range(1, 7)]
    assert abs(coefficients[0].imag) > arb("1.5")
    assert all(abs(c) < 50 for c in coefficients)
    reference = [acb("2.8615","1.5245"), acb(".6266",".2809"), acb(".5380","-2.0269"),
                 acb("2.9915","-4.2194"), acb("8.7581","-4.5981"), acb("18.3646",".4475")]
    assert all(abs(c-r) < arb(".002") for c,r in zip(coefficients,reference))
    print("J1:", *coefficients, flush=True)


def inverse():
    nums = [1000000000, -1527632997, 104815195, 26705671, -3527410, 81601, 25285, -2556, -97, 28]
    p = fmpq_poly([fmpq(n,10**9) for n in nums])
    t = fmpq_poly([fmpq(1,2),1])
    q0 = p(1)
    a = q0*q0*t
    s = p(a)**2
    c = 2*p.derivative()(s)*p(a)
    pi = p(t)-2*t*p.derivative()(t)
    sa, aa = s-fmpq(1,2), a-fmpq(1,2)
    norm = lambda poly, start=0: sum(abs(x) for x in poly.coeffs()[start:])
    maxima = [fmpq(n,1000) for n in (240,1261,580,761,2861,3385)]
    assert all(norm(poly)<bound for poly,bound in zip((a,s,aa,sa,c,pi),maxima))
    low = [sa**i+c*aa**i-pi/2**i for i in range(14)]
    residual = max(norm(col,14) for col in low)
    assert residual < fmpq(1,1000)
    tail = norm(sa)**14+norm(c)*norm(aa)**14+norm(pi)/2**14
    assert tail < fmpq(24,1000)

    def truncate(x):
        x *= 10**9
        magnitude = abs(int(x.numerator))//int(x.denominator)
        return fmpq(-magnitude if x < 0 else magnitude,10**9)
    mat = fmpq_mat([[truncate(col[j]-q0*(i==j)) for i,col in enumerate(low)] for j in range(14)])
    inv = mat.inv()
    bound = max(sum(abs(inv[j,i]) for j in range(14)) for i in range(14))
    assert bound < fmpq(6758,1000)
    print("Dinv inverse norm, low tail, high tail:",float(bound),float(residual),float(tail),flush=True)


def census(points):
    u,v,z,_ = points
    x,y = u.real/abs(z),v.real/abs(z)
    t = y/x
    theta = z.arg()
    sins = [abs((j*theta).sin()).lower() for j in range(1,1001)]
    assert min(sins[:999]) > arb("1e-5")
    assert min(sins[:499]) > arb(".005") and min(sins) > arb(".0001")
    vals = [acb(0,j*theta).exp()-x**j for j in range(1000)]
    diffs = [x**j-y**j for j in range(1000)]
    powers = [t**j for j in range(3001)]
    radii = [abs(y)**j for j in range(3001)]
    total = directs = last = 0
    lower = arb(1)
    for k in range(1,26):
        for m in range(k+1,1000):
            total += 1
            base = (vals[k]*vals[m].conjugate()).imag
            osc = diffs[k]*vals[m].conjugate()-diffs[m]*vals[k].conjugate()
            sign = -base-osc.imag

            def passes(a,b):
                error = radii[a]*abs(osc)
                left = base+sign*powers[a]
                right = base if b is None else base+sign*powers[b]
                return min(left.lower(),right.lower())>error or max(left.upper(),right.upper())<-error

            for start in (1,2):
                end = 2998+start
                assert passes(end,None), (k,m,start)
                pending = [(start,end)]
                while pending:
                    a,b = pending.pop()
                    if passes(a,b):
                        continue
                    if a<b:
                        mid = a+2*((b-a)//4)
                        pending += [(a,mid),(mid+2,b)]
                        continue
                    witness = abs(base+sign*powers[a]+(y**a*acb(0,-a*theta).exp()*osc).imag).lower()
                    assert a<=80 and witness>0, (k,m,a,witness)
                    lower = min(lower,witness)
                    last = max(last,a)
                    directs += 1
    assert total == 24650
    print("minimum sine:",min(sins[:999]),"G census:",total,directs,last,lower,flush=True)


def g4(points):
    """The bounds (G4) and (C5) at the certified centers."""
    u, v, z, _ = points
    U, V, Rz = u.real/Q, abs(v)/Q, abs(z)/Q
    s2 = 2*Q*f_coefficient(v, 0)*f_coefficient(v, 1)
    s3 = 2*Q*f_coefficient(z, 0)*f_coefficient(z, 1)
    zs3 = (z/Q)*s3
    assert arb("4.33") < U < arb("4.35") and arb("4.27") < V < arb("4.29")
    assert arb(".985") < V/U < arb(".987")
    assert 9 < Rz < 10 and arb("2.16") < Rz/U < arb("2.18")
    assert arb("-1.1") < s2.real < arb("-1.06") and abs(s2.imag) < arb("1e-9")  # S_*'(v) is real; the ball adds a nonreal error
    assert abs(zs3.imag) > 4 and abs(zs3) < 11
    for w in (u, v, z):
        fQ = f_coefficient(Q*w, 0)
        S = fQ**2
        assert abs(Q*w-arb(".5")) < 1 and abs(S-arb(".5")) < arb(".9")
        assert abs(2*f_coefficient(S, 1)*fQ) < 8
        assert abs(f_coefficient(w, 0)-2*w*f_coefficient(w, 1)) < 15
        assert abs(f_coefficient(w, 0)) < arb("2.2") and abs(f_coefficient(w, 1)) < arb("2.27")
    angle = abs(z.arg())/arb.pi()
    assert arb(252)/635 < angle < arb(227)/572
    print("G4: u, |v|, R, |v|/u, R/u:", U, V, Rz, V/U, Rz/U, flush=True)
    print("G4: S'(v), z S'(z):", s2, zs3, flush=True)
    print("C5: |arg z|/pi:", angle, flush=True)


if __name__ == "__main__":
    for name in sys.argv[1:]:
        if name == "inverse":
            inverse()
        elif name == "velocity":
            velocity_and_log(sites())
        else:
            globals()[name](sites())
