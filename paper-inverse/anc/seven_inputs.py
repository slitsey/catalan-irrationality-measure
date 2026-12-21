"""Section 13: the transport inequalities and the model of Remark 13.4.

Part 1 (Section 13.1, display (13.1)).
Outward-rounded ball arithmetic (python-flint arb/acb, 160 bits), with
Lanford's table through degree 24 (error below 7e-13 on |t| <= 1.8) and the
rounded center disks of Appendix A.4 (checked there by centers.py).
For tau(w) = S(w)/(w S'(w)), S(w) = Q f(w)^2 in the scaled plane, it checks
  * C_* = tau(w_4): Re C_* > .58, |Im C_*| > .14, |C_*| < .62;
  * L_* = Q/(w_3 S'(w_3)): |Im L_*| > .03, |L_*| < .25;
  * |Im(C_* conj(L_*))| > .01;
  * |Im tau(w_N)| > .1 for every even N with 4 <= N <= 40, on the center
    disks of radius 2e-11, and |Im tau| > .1 on the disk of radius 1e-10
    about the limit beta, which contains w_N for N >= 41 by (N4).
    The smallest lower endpoint is printed rounded downward.  This last
    check is not used in the paper.
Part 2 (Remark 13.4).  Exact integer arithmetic for the model with nodes
3, -1, -7 -+ 3i, 6 -+ 9i and powers {1,2,3,4,5,7,8}: the node polynomial,
the rank five of the evaluation matrix, the kernel x chi, x^2 chi, and the
projected moving quadratic 8383644.
Stops with an AssertionError if any inequality fails.

Run:  python -I seven_inputs.py
If python-flint is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
from fractions import Fraction
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True
from flint import acb as C, arb as R, ctx

ctx.prec = 160

# Lanford, Table 1, through the coefficient of t^24 (Section 2.2).
p = list(map(R, """1 -1.527632997036301454035890310240 .104815194787303733216742613801
.026705670525193354032652094944 -.003527409660908709170234190769
.000081600966547531745172190486 .000025285084233963536176262552
-2.5563171662784938463532541e-6 -9.6512715508912032163725768e-8
2.8193463974504091370756629e-8
-2.77305116e-10 -3.02842702e-10 2.67058928e-11 9.96229164e-13
-3.62420298e-13 2.17965774e-14 1.52923289e-15 -3.18472878e-16
1.13467210e-17 1.88167605e-18 -2.27561256e-19 -9.82244762e-22
2.06412975e-21 -1.24932005e-22 -1.07706120e-23""".split()))
assert len(p) == 25

# Rounded centers of Appendix A.4 (levels 1 to 40 and the limit),
# scaled plane, units 10^-14.
raw = [
    (69283521707339, 0), (-68321842108057, 0),
    (47896955197994, -142598281635614), (-94286722050437, -106193761212432),
    (-29598549478180, -163431008227590), (-72848245305218, -144744397436872),
    (-53196836219045, -159398662532390), (-64541178999903, -153845029924914),
    (-59280715587446, -157578689139899), (-62216239904532, -156095406157034),
    (-60845592705955, -157055566886149), (-61604036167463, -156669206675858),
    (-61249234037301, -156916905677508), (-61445139689128, -156816899485869),
    (-61353448868442, -156880855431015), (-61404048260711, -156855011393081),
    (-61380362890538, -156871528587422), (-61393431739420, -156864852636533),
    (-61387314060416, -156869118600921), (-61390689479972, -156867394275450),
    (-61389109393514, -156868496080576), (-61389981195338, -156868050718425),
    (-61389573090421, -156868335291666), (-61389798258943, -156868220263484),
    (-61389692853756, -156868293762881), (-61389751010162, -156868264053445),
    (-61389723786163, -156868283036828), (-61389738806768, -156868275363489),
    (-61389731775367, -156868280266507), (-61389735654881, -156868278284641),
    (-61389733838815, -156868279550990), (-61389734840814, -156868279039115),
    (-61389734371761, -156868279366187), (-61389734630557, -156868279233980),
    (-61389734509410, -156868279318456), (-61389734576252, -156868279284310),
    (-61389734544962, -156868279306128), (-61389734562226, -156868279297309),
    (-61389734554144, -156868279302944), (-61389734558603, -156868279300666),
    (-61389734557342, -156868279301835),
]
centers = [C(x, y)/10**14 for x, y in raw]
beta = centers[-1]


def ball(r):
    return R(0, r)


def box(r):
    return C(ball(r), ball(r))


def pd(z):
    v = d = C(0)
    for c in reversed(p):
        d, v = d*z+v, z*v+c
    return v, d


q = sum(p)
Q = q*q+ball("6e-13")          # encloses Q_* (Section 2.2: |Q_*-Q_c| small)


def shat(w):
    """Enclosures of S(w) = Q f(w)^2 and S'(w) = 2 Q f f'."""
    v, d = pd(w)
    f = v+box("7e-13")
    fp = d+box("7e-12")
    return Q*f*f, 2*Q*f*fp


def tau(w):
    s, sp = shat(w)
    return s/(w*sp)


# Part 1.
w3 = centers[2]+box("2e-11")
w4 = centers[3]+box("2e-11")
cstar = tau(w4)
assert cstar.real > R(".58") and abs(cstar.imag) > R(".14")
assert abs(cstar) < R(".62")
lstar = Q/(w3*shat(w3)[1])
assert abs(lstar.imag) > R(".03") and abs(lstar) < R(".25")
prod = cstar*lstar.conjugate()
assert abs(prod.imag) > R(".01")
print("C_* =", cstar.mid().str(6, radius=False))
print("L_* =", lstar.mid().str(6, radius=False))
print("Im(C_* conj L_*) =", prod.imag.mid().str(6, radius=False))
print("PASS: Re C_* > .58, |Im C_*| > .14, |C_*| < .62, |Im L_*| > .03, "
      "|L_*| < .25, |Im(C_* conj L_*)| > .01")

smallest = None
for N in range(4, 41, 2):
    t = tau(centers[N-1]+box("2e-11"))
    assert abs(t.imag) > R(".1")
    m = abs(t.imag).lower()
    smallest = m if smallest is None else min(smallest, m)
    if N in (4, 6, 8):
        print("tau(w_%d) =" % N, t.mid().str(5, radius=False))
# The tail: |s_j| = |log(w_j/beta)| for j = 19, 20, then (N4).
kappa = abs(shat(beta+box("2e-11"))[1])**2
mu = 1/kappa
assert mu < R(".2583")
for j in (19, 20):
    sj = abs((centers[j-1]/beta).log())+R("2e-11")
    assert sj < R("1.6e-5")
# For N >= 41, |s_N| <= 1.001 mu^11 1.6e-5 and |w_N - beta| <= 1.01 |beta| |s_N|.
bound = R("1.001")*mu**11*R("1.6e-5")*R("1.01")*abs(beta)
assert bound < R("1e-10")
t = tau(beta+box("1e-10"))
assert abs(t.imag) > R(".1")
smallest = min(smallest, abs(t.imag).lower())
print("tau(beta) =", t.mid().str(5, radius=False))
# smallest is a lower endpoint; the printed bound is rounded downward.
assert smallest > R(".1461")
print("smallest |Im tau(w_N)| over even N >= 4 is above 0.1461")
print("PASS: |Im tau(w_N)| > .1 for every even N >= 4")

# Part 2: exact integer polynomial arithmetic.


def pmul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def pmod(a, m):
    """Remainder of a modulo the monic m (lists of ascending coefficients)."""
    a = list(a)
    k = len(m)-1
    for i in range(len(a)-1, k-1, -1):
        c = a[i]
        if c:
            for j in range(k+1):
                a[i-k+j] -= c*m[j]
    return (a+[0]*k)[:k]


chi = pmul(pmul([-3, 1], [1, 1]), pmul([58, 14, 1], [117, -12, 1]))
assert chi == [-20358, -16398, 4881, 922, 0, 0, 1]
powers = [1, 2, 3, 4, 5, 7, 8]


def column(e):
    return pmod([0]*e+[1], chi)


def rank(cols):
    rows = [[Fraction(col[i]) for col in cols] for i in range(6)]
    r = 0
    ncol = len(cols)
    for c in range(ncol):
        piv = next((i for i in range(r, 6) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(6):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]/rows[r][c]
                rows[i] = [x-f*y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


assert rank([column(e) for e in powers]) == 5
assert rank([column(e) for e in range(1, 6)]) == 5
for P in (pmul([0, 1], chi), pmul([0, 0, 1], chi)):
    assert all(P[e] == 0 for e in range(len(P)) if e not in powers)
    assert pmod(P, chi) == [0]*6
# Projected moving quadratic for P = x chi: the coefficient of x^5 in
# (P')^2 / x modulo chi.  Division by x modulo chi: x * a = (chi - chi_0),
# so 1/x = -a/chi_0 with a = (chi - chi_0)/x.
P = pmul([0, 1], chi)
dP = [i*P[i] for i in range(1, len(P))]
obstruction = pmod(pmul(dP, dP), chi)
a = chi[1:]
value = Fraction(-pmod(pmul(obstruction, a), chi)[5], chi[0])
assert value == 8383644
print("model: rank 5, kernel x chi and x^2 chi, projected quadratic", value)
print("PASS: transport inequalities and the model of Remark 13.4")
