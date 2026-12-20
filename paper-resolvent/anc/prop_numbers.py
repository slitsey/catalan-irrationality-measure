"""prop_numbers.py: rigorous enclosures of the constants of Proposition 2.1.

Reads the 54 coefficients of the polynomial P_f from low5.js (the same list as
in cones5.js) and uses exact rational interval arithmetic (fractions.Fraction).
Only the Python standard library. Run:  python prop_numbers.py   (compare prop_numbers.out)

Facts used (Proposition 9.1 of the paper, enclosure of the fixed point):
f = P_f + e with e analytic on the disk |t-1| <= 2.5 and sup|e| <= 1e-15
there. For real t in [0,1] (so |x| = |t-1|/2.5 <= .4), Cauchy's estimate on the
disk of radius .6 in x gives |f'(t) - P_f'(t)| <= 1e-15/(2.5*.6).
The monotonicity f' < 0 on [0,1] is checked below on P_f' with this allowance.
"""
from fractions import Fraction as Fr
import sys, os

here = os.path.dirname(os.path.abspath(__file__))
text = open(os.path.join(here, "low5.js"), encoding="utf8").read()
start = text.index("const initialCoefficients = [")
end = text.index("].map(toFixed)", start)
lines = text[start:end].split("\n")[1:]
coef = []
for line in lines:
    s = line.strip().rstrip(",").strip('"')
    if s:
        coef.append(Fr(s) if "e" not in s else Fr(s))  # Fraction parses decimals and exponents exactly
assert len(coef) == 54, len(coef)
EPS = Fr(1, 10**15)
DEPS = EPS / (Fr(5, 2) * Fr(3, 5))

class I:
    def __init__(s, lo, hi=None):
        s.lo = Fr(lo); s.hi = Fr(lo if hi is None else hi)
        assert s.lo <= s.hi
    def __add__(s, o):
        o = o if isinstance(o, I) else I(o); return I(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o):
        o = o if isinstance(o, I) else I(o); return I(s.lo - o.hi, s.hi - o.lo)
    def __mul__(s, o):
        o = o if isinstance(o, I) else I(o)
        p = [s.lo*o.lo, s.lo*o.hi, s.hi*o.lo, s.hi*o.hi]; return I(min(p), max(p))
    __rmul__ = __mul__
    def inv(s):
        assert s.lo > 0 or s.hi < 0
        return I(1/s.hi, 1/s.lo)

def horner(c, x):
    v = I(0)
    for a in reversed(c): v = v * x + a
    return v

dcoef = [j * coef[j] for j in range(1, len(coef))]

def P(x): return horner(coef, x)
def dP(x): return horner(dcoef, x)
def dec(x, d=15, up=True):
    # decimal string of a Fraction rounded outward to d digits
    n = x * 10**d
    k = -((-n.numerator) // n.denominator) if up else n.numerator // n.denominator
    sgn = "-" if k < 0 else ""
    k = abs(k); s = str(k).rjust(d + 1, "0")
    return sgn + s[:-d] + "." + s[-d:]
def show(name, v, lo, hi):
    ok = lo < v.lo and v.hi < hi
    print(f"{name:8s} in ({dec(v.lo,12,False)}, {dec(v.hi,12,True)})   paper bracket ({float(lo)}, {float(hi)})   {'OK' if ok else 'FAIL'}")
    assert ok, name

def widen(v, e): return I(v.lo - e, v.hi + e)

# monotone decrease of f on [0,1]: P_f' + allowance < -1 on 256 pieces
N = 256
for k in range(N):
    d = widen(dP(I(Fr(k, N), Fr(k + 1, N))), DEPS)
    assert d.hi < -1, (k, float(d.hi))
print("f' < -1 on [0,1]: checked on 256 subintervals")

q = widen(P(I(1)), EPS)                 # f(1) = q
a = -q; Q = a * a
fQ = widen(P(Q), EPS)                   # f(Q)
S1 = fQ * fQ                            # S(1) = f(Q)^2
fp0 = widen(dP(I(0)), DEPS)             # f'(0)
beta = (-fp0).inv()
# psi: the zero of the decreasing function f in [0,1]; bisection on rigorous signs
lo, hi = Fr(0), Fr(1)
for _ in range(40):
    mid = (lo + hi) / 2
    v = widen(P(I(mid)), EPS)
    if v.lo > 0: lo = mid
    elif v.hi < 0: hi = mid
    else: raise SystemExit("sign undecided")
# now f(lo) > 0 > f(hi), so psi in (lo, hi) (f is continuous and strictly decreasing)
psi = I(lo, hi)

print("rigorous enclosures (exact rational interval arithmetic):")
show("q=f(1)", -a, Fr(-4, 10), Fr(-399, 1000))
show("a", a, Fr(3995, 10000), Fr(3996, 10000))
show("Q", Q, Fr(1596, 10000), Fr(1597, 10000))
show("psi", psi, Fr(69, 100), Fr(70, 100))
show("beta", beta, Fr(597, 1000), Fr(70, 100))
show("f(Q)", fQ, Fr(75, 100), Fr(1))
show("S(1)", S1, Fr(56, 100), Fr(1))
show("f'(0)", fp0, Fr(-2), Fr(-1))
print("S(1) > .56 > a:", S1.lo > Fr(56, 100) > a.hi)
