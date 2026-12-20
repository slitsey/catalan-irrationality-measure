"""Section 2 (Lemma 2.1 and Section 2.2-2.3): exact rational checks (producer).

Exact rational arithmetic (Python fractions; python-flint fmpq for one
step).  Uses the degree-nine polynomial p of Section 2.2 and upper bounds
for the absolute values of Lanford's entries 10 to 40.  Checks the table of
centers (residuals in units 1e-7 below 3,3,7,12,6,7,14,6,1,12, the rounded
derivatives v_j, |v_j| > 1.04), the phase condition |Re V_j| < |Im V_j|/4
and .020 < |z_j - z_inf| < .045 for j = 8, 9, the tail sums 3.31e-7, 3.8e-9,
1e-10 at 1.8, the errors 6e-7 on |t| <= 1.8 and 6e-9 at t = 1, the bound
|Q_* - Q_c| < 6e-9, the coefficient sums 4.29, 2.26, .66, Re p' < -.7, the
bounds (Tbounds), the Rouche margin, the product error 1.003^16 1.02^2 < 1.10,
the Koenigs squared-ratio error < .49, and the nontangential cone
Re(phi(Y_8)/b_*) < -.2|phi(Y_8)/b_*| of Theorem 9 (scalar product below
-.026, length product below .076).  Prints PASS at the end.

Run:  python sec2_rational.py
If python-flint is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True
from fractions import Fraction as R
from math import isqrt
from typing import NamedTuple

class Z(NamedTuple):
    x: R
    y: R = R(0)
    def __add__(self, t): return Z(self.x+t.x, self.y+t.y)
    def __sub__(self, t): return Z(self.x-t.x, self.y-t.y)
    def __mul__(self, t): return Z(self.x*t.x-self.y*t.y, self.y*t.x+self.x*t.y)
    def conj(self): return Z(self.x,-self.y)
    def sq(self): return self.x**2 + self.y**2
    def __truediv__(self,t): return self*t.conj()*Z(1/t.sq())
    def rnd(self,n=11): return Z(round(self.x,n),round(self.y,n))
    def fmt(self,n=8): return tuple(round(x*10**n) for x in self)

Q0 = R('.15962844')
def sqrt_floor(x,n=13):
    return R(isqrt(int(x*10**(2*n))),10**n)

from flint import fmpq
from math import prod
a = [R(i,10**9) for i in (10**9,-1527632997,104815195,26705671,-3527410,81601,25285,-2556,-97,28)]
points = [(692835,0),(-683218,0),(478970,-1425983),(-942867,-1061938),
          (-295986,-1634310),(-728482,-1447444),(-531968,-1593987),
          (-645412,-1538450),(-592807,-1575787),(-613897,-1568683)]
z = [Z(R(x,10**6),R(y,10**6)) for x,y in points]
derivatives = [(0,0),(-1083,0),(286,-1011),(-1393,-1048),(-432,-1715),
               (-1117,-1572),(-794,-1753),(-980,-1697),(-891,-1742),(-925,-1737)]
residual_caps = (3,3,7,12,6,7,14,6,1,12)
def eval_pair(t):
    p = d = Z(R(0))
    for c in reversed(a):
        d,p = d*t+p,p*t+Z(c)
    return p,d
def mag(x,scale=10**6):
    return int(scale*sqrt_floor(x.sq()))+1
h = Z(R(1))
for j,t in enumerate(z):
    p,d = eval_pair(t)
    sp = Z(2*Q0)*p*d
    v = sp.rnd(3)
    target = z[j-1] if j != 9 else t
    err = Z(Q0)*p*p - target.conj() if j else p
    print(j+1,t.fmt(6),'residual x1e7 <',mag(err,10**7),'D x1000',v.fmt(3),'f x100',p.fmt(2))
    assert t.sq()<R('1.69')**2
    assert err.sq() < R(residual_caps[j],10**7)**2
    assert v.fmt(3) == derivatives[j]
    if not j: continue
    assert (v-sp).sq() < R('.001')**2
    assert v.sq()>R('1.04' if j<3 else '1.70')**2
    if j == 9:
        assert (R('1.96')+R('.003'))**2 < v.sq() < (R('1.98')-R('.003'))**2
        assert R('.25')*R('1.98')**2 < 1 < R('.27')*R('1.96')**2
        break
    h = h.conj()*v*v
    if j>=7:
        w = t-z[-1]
        g = h*w*w
        print('phase proxy x1e4', (g/Z(sqrt_floor(g.sq()))).fmt(4),'disp x1e6 <',mag(w))
        assert 4*abs(g.x)<abs(g.y)
        assert g.y**2 > R('.95')**2*g.sq()
        assert R('.020')**2 < w.sq()<R('.045')**2
# Upper bounds for the absolute Lanford coefficients, rows 10-40.
bounds = '2.8e-10 3.1e-10 2.7e-11 1e-12 3.7e-13 2.2e-14 1.6e-15 3.2e-16 1.2e-17 1.9e-18 2.3e-19 1e-21 2.1e-21 1.3e-22 1.1e-23 1.9e-24 2.6e-26 1.6e-26 1.3e-27 5.6e-29 1.6e-29 5.1e-31 1.1e-31 1.1e-32 5.3e-34 1.8e-34 1.4e-35 1.9e-38 8.1e-38 6.3e-39 1.8e-40'
r = R('1.8')
b = [R(x) for x in bounds.split()]
assert len(b)==31
for i,k,cap in [(10,12,3310),(13,16,38),(17,40,1)]:
    tail = sum(b[l-10]*r**l for l in range(i,k+1))
    assert tail*10**10 < cap
    print(i,k,'tail x1e10 <',int(10**10*tail)+1)
e = [R(0)]+[R('5e-10')]*9+b
for t in [r,R(1)]:
    error = sum(v*t**i for i,v in enumerate(e))+R('5.5e-13')
    print(t,'p error x1e10 <',int(error*10**10)+1)
    assert error < (R('6e-9') if t==1 else R('6e-7'))
    if t==1:
        assert abs(sum(a)**2-Q0)+error < R('6e-9')
        print('Q error x1e10 <',int((abs(sum(a)**2-Q0)+error)*10**10)+1)
for n in range(3):
    m = sum(abs(a[i])*prod(range(i-n+1,i+1))*r**(i-n) for i in range(n,len(a)))
    assert m < R(('4.29','2.26','.66')[n])
    print('absolute norm',n,'x1e3 <',int(m*1000)+1)
f,df,ddf = R('4.29'),R('2.26'),R('.66')
ef,ed,eq = R('6e-7'),R('6e-6'),R('6e-9')
assert 2*a[1]+df+ed < R('-.7')
assert Q0+eq < R('.16')
assert eq*f**2 + R('.16')*ef*(2*f+ef) < R('1e-6')
assert 2*eq*f*df+R('.32')*((df+ed)*ef+f*ed) < R('.00002')
assert R('.32')*((df+ed)**2+(f+ef)*(ddf+R('.00012'))) < 5
rho = R('.0002')
assert R('1.038')*rho > rho+R('4e-6')+R('2.5')*rho**2
assert R('.001')+R('.00002')+5*rho < R('.003')
assert R('1.003')**16*R('1.02')**2 < R('1.10')
assert R('.045')+2*rho < R('.03')*(abs(z[-1].y)-rho)
x = fmpq(3,100)
u = (1-x)**-2-1
v = (1+x)/(1-x)**3-1
d = (u+v)/(1-v)
print('Koenigs squared error x1e3 <',int(1000*(2*d+d*d))+1)
assert 2*d+d*d < fmpq(49,100)
# Theorem 9: the nontangential sequence at the index 8.
# The disks D(z_8, rho) and D(z_inf, rho) contain w_8 and beta.
w = z[7]-z[-1]
beta = z[-1]
dot = w.x*beta.x+w.y*beta.y
lw = sqrt_floor(w.sq())+R(1,10**13)
lb = sqrt_floor(beta.sq())+R(1,10**13)
assert dot+2*rho*lb+rho*lw+2*rho*rho < R('-.026')
assert (lw+2*rho)*(lb+rho) < R('.076')
assert R('-.026')/R('.076') < R('-.34')
assert (1-R('.03'))**-2-1 < R('.064')
assert (R('.34')-R('.064'))/(1+R('.064')) > R('.2')
print('Thm 9 scalar product x1e6 <',int(10**6*(dot+2*rho*lb+rho*lw+2*rho*rho))+1,
      ' length product x1e6 <',int(10**6*(lw+2*rho)*(lb+rho))+1)
print('PASS')
