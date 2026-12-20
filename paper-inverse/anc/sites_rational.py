"""Appendix A.2 and Lemma 11.3: exact rational checks (producer).

Exact rational arithmetic (python-flint fmpq, fmpq_poly, fmpq_mat; Python
fractions).  Uses the degree-nine polynomial p_9 of Section 2.2.

  (Dinv): the coefficient norms of A_0, S_0, A_0 - 1/2, S_0 - 1/2, c_0, pi_0
  (printed as "upper norms"), the 14 x 14 low block truncated toward zero to
  multiples of 1e-9 and inverted exactly (column-sum norm of the inverse,
  printed first on the line "14"), the omitted low-column norm (< .001) and
  the high-column bound (< .024);
  (C5): rounded centers of Q_*u, Q_*v, Q_*z with residuals below 6e-8, and
  252/635 < |arg z|/pi < 227/572 by the alternating arctangent series;
  the constants in the proof of the three-column lemma (|sin 5 arg z| > .049,
  4.6, 21.7, 1.06, 62.7, 63.7, 102, 78), and the bounds 63 and 1.51 of the
  original derivation.

Prints "support constants PASS" at the end.

Run:  python sites_rational.py
If python-flint is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True
from fractions import Fraction
from typing import NamedTuple

class Z(NamedTuple):
    x: Fraction
    y: Fraction = Fraction(0)
    def __add__(self, t): return Z(self.x+t.x, self.y+t.y)
    def __sub__(self, t): return Z(self.x-t.x, self.y-t.y)
    def __mul__(self, t): return Z(self.x*t.x-self.y*t.y, self.y*t.x+self.x*t.y)
    def conj(self): return Z(self.x,-self.y)
    def sq(self): return self.x**2 + self.y**2
    def __truediv__(self,t): return self*t.conj()*Z(1/t.sq())
    def rnd(self,n=11): return Z(round(self.x,n),round(self.y,n))
    def fmt(self,n=8): return tuple(round(x*10**n) for x in self)


from flint import fmpq as R, fmpq_poly as Poly, fmpq_mat as Mat

p = Poly([R(i,10**9) for i in (10**9,-1527632997,104815195,26705671,-3527410,
                               81601,25285,-2556,-97,28)])
q = p(R(1))
Q = q*q
x = Poly([0,1])
t = x + R(1,2)
A = Q*t
S = p(A)**2
c = 2*p.derivative()(S)*p(A)
pi = p(t)-2*t*p.derivative()(t)
def norm(u):
    return sum(abs(b) for b in u.coeffs())

def show(u):
    return (int(u*100000)+1)/100000

print("upper norms",*[show(norm(a)) for a in (A,S,A-R(1,2),S-R(1,2),c,pi)])
def check(n):
    cols = [(S-R(1,2))**i+c*(A-R(1,2))**i-pi*R(1,2)**i for i in range(n)]
    M=Mat([[cols[i][j]-q*(i==j) for i in range(n)] for j in range(n)])
    # Integer rounding first, so the matrix inversion uses small integers.
    H=10**9
    W=Mat([[int(b*H) for b in row] for row in M.tolist()]).inv()*H
    cn = max(sum(map(abs,col)) for col in W.transpose().tolist())
    lowerr=max(sum(abs(b) for b in col.coeffs()[n:]) for col in cols)
    tail=norm(S-R(1,2))**n+norm(c)*norm(A-R(1,2))**n+norm(pi)*R(1,2)**n
    print(n,*[show(a) for a in [cn, lowerr,tail,cn*(lowerr+tail)]])
    assert cn < 7 and lowerr<R(1,1000) and tail<R(24,1000)
check(14)

from fractions import Fraction as F
def evaluate(coeffs, z):
    value = Z(F(0))
    for t0 in reversed(coeffs):
        value = value*z+Z(F(str(t0)))
    return value

a = [Z(F(i,10**8),F(j,10**8)) for i,j in
     ((69283522,0),(-68321842,0),(47896955,-142598282))]
for i,z in enumerate(a):
    f=evaluate(p.coeffs(),z)
    res=f if i==0 else Z(F(str(Q)))*f*f - a[i-1].conj()
    assert res.sq() < F(6,10**8)**2
    if i:
        w=evaluate(p.coeffs(),Z(F(str(Q)))*z)
        assert (w*w-Z(F(1,2))).sq() < F(9,10)**2
def arctan(x,l):
    return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(l))
frac=F(47896955,142598282)
L=F(1,2)-arctan(frac,11)/F('3.1415926')
U=F(1,2)-arctan(frac,10)/F('3.1415927')
assert F(252,635)<L-F(5,10**7)<U+F(5,10**7)<F(227,572)
assert 227*635-252*572==1
assert F(987,1000)**1000 < F(21,10**7)
# |sin 5 arg z| > .049 (used in Lemma 11.3), then an earlier form of the
# three-column estimates (63, 1.51), which the paper does not use.
theta5=(2-5*F(227,572))*F("3.1415926")
assert theta5-theta5**3/6 > F(".049")
assert F("2.16")**4*F(".049") > 1+F("2.16")**(-5)
assert (F("2.18")**5+F(".215"))/(1-F(".215")) < 63
assert (1+F(".985")**7)/(1-F(".985")**2) > 63
T=F("2.16")
assert (1+T**(-1))*(1+T**(-5))/((1-T**(-7))*(1-T**(-11))) < F("1.51")
assert F("1.51")*T**(-6) < F(1,49)
# The constants in the proof of the three-column lemma, as stated in Lemma 11.3.
assert F("2.16")**2 > F("4.6")
assert F("2.16")**4 > F("21.7") and F("21.7")*F(".049") > F("1.06") > 1+F("2.16")**(-5)
assert (F("2.18")**7+1)/(F("2.18")**2-1) < F("62.7")
assert (1+F(".985")**7)/(1-F(".985")**2) > F("63.7")
assert (2**7-F(1, 4))/(1+F(1, 4)) >= 102 and 2/(1-F(".987")**2) < 78
# Positive-ratio checks only. No value of a critical point is assumed algebraic.
print("support constants PASS")
