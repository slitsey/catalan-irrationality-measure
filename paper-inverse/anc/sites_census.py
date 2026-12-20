"""Appendices A.2 and A.3: the three-site inequalities (producer).

Outward-rounded ball arithmetic (python-flint arb/acb, 128 bits; series
truncated at order 9), Lanford's table through degree 24 with error 7e-13.
Computes the first three scaled centers, the bounds (G4) and the
substitutions used for (C6) (|S_*(t) - 1/2| < .9, |2 f_*'(S_*(t)) f_*(Q_*t)| < 8,
|pi_*(t)| < 15, |f_*(t)| < 2.2, |f_*'(t)| < 2.27 at the three centers), the six normalized logarithmic
coefficients (J1) of the threefold return (each within .002 of the
displayed values, |Im [w]l| > 1.5), the sine bound (sine1000),
|sin(l arg z)| > 1e-5 for 1 <= l < 1000, and the census (census): for all
24,650 pairs 1 <= k <= 25, k < m < 1000 and all h >= 1, the two-row
determinant is nonzero, by monotonicity on each parity, bisection, and a
direct evaluation of the oscillatory term for the few remaining h (all
h <= 80).  Prints "four-column range PASS 1000 24650" at the end.

Run:  python sites_census.py
If python-flint is not installed, set ANC_PYLIBS to a folder holding it.
"""
import os
import sys
if os.environ.get("ANC_PYLIBS"):
    sys.path.insert(0, os.environ["ANC_PYLIBS"])
sys.dont_write_bytecode = True
from flint import arb as R, acb as C, acb_series as Series, ctx
ctx.prec=128
ctx.cap=9
# Lanford Table 1, through row 24. Tail and rounding checked below.
p=list(map(R,"""1 -1.527632997036301454035890310240 .104815194787303733216742613801
.026705670525193354032652094944 -.003527409660908709170234190769
.000081600966547531745172190486 .000025285084233963536176262552
-2.5563171662784938463532541e-6 -9.6512715508912032163725768e-8
2.8193463974504091370756629e-8
-2.77305116e-10 -3.02842702e-10 2.67058928e-11 9.96229164e-13
-3.62420298e-13 2.17965774e-14 1.52923289e-15 -3.18472878e-16
1.13467210e-17 1.88167605e-18 -2.27561256e-19 -9.82244762e-22
2.06412975e-21 -1.24932005e-22 -1.07706120e-23""".split()))
assert len(p)==25
assert (sum(abs(p[j])*R('1.8')**j*R('1e-7') for j in range(10,25))+
        sum(R('2e-24')*R('1.8')**j for j in range(25,41))+R('5.51e-13'))<R('7e-13')
def pd(z):
    v=d=C(0)
    for c in reversed(p): d,v=d*z+v,z*v+c
    return v,d
q=sum(p)
Q=q*q
def mid(z):return C(z.real.mid(),z.imag.mid())
xs=[]
for i,seed in enumerate([C('.69283522'),C('-.68321842'),C('.47896955','-1.42598282')]):
    z=seed
    for _ in range(4):
        v,d=pd(z)
        if i:v,d=Q*v*v-xs[-1],2*Q*v*d
        z=mid(z-v/d)
    v,d=pd(z)
    if i:v,d=Q*v*v-xs[-1],2*Q*v*d
    assert abs(v)<R('1e-20') and abs(d)>R('1.03') and abs(z)<R('1.51')
    assert abs(pd(z)[0])+R('1e-9') < R('2.2')
    xs.append(z)
print("scaled centers",xs)
# f error < 7e-13; Q error < 6e-13.
assert R('1.03')*R('2e-11')>R('1e-11')+R('5e-12')+R('1e-18')
assert R('2.2')**2*R('6e-13')+R('.16')*R('4.5')*R('7e-13') < R('5e-12')
def b(r):return R(0,r)
u=xs[0].real+b('1e-12')
v=xs[1].real+b('1e-11')
z=xs[2]+C(b('2e-11'),b('2e-11'))
Q=Q+b('6e-13')
# (G4) and the substitutions behind (C6), on the three center disks.
# Errors: 7e-13 for f_* and 7e-12 for f_*' (Cauchy) on |t| <= 1.51.
def fb(w): return pd(w)[0]+C(b('7e-13'),b('7e-13'))
def db(w): return pd(w)[1]+C(b('7e-12'),b('7e-12'))
U, V, Rz = u/Q, abs(v)/Q, abs(z)/Q
s2 = 2*Q*fb(v)*db(v)
s3 = 2*Q*fb(z)*db(z)
zs3 = (z/Q)*s3
h1 = 2*db(C(0))*Q**2*db(u)**2
h2 = h1*s2**2/(q+b('7e-13'))
assert R('4.33') < U < R('4.35') and R('4.27') < V < R('4.29')
assert R('.985') < V/U < R('.987') and 9 < Rz < 10 and R('2.16') < Rz/U < R('2.18')
assert R('-1.1') < s2.real < R('-1.06') and abs(s2.imag) < R('1e-9')
assert abs(zs3.imag) > 4 and abs(zs3) < 11
assert R('.03') < abs(h1) < 1 and abs(h2) > R('.06')
for w in (u, v, z):
    fQ = fb(Q*w)
    S = fQ**2
    assert abs(Q*w-R('.5')) < 1 and abs(S-R('.5')) < R('.9')
    assert abs(2*db(S)*fQ) < 8 and abs(fb(w)-2*w*db(w)) < 15
    assert abs(fb(w)) < R('2.2') and abs(db(w)) < R('2.27')
print("G4: u, |v|, R, |v|/u, R/u =", *(x.mid().str(6) for x in (U, V, Rz, V/U, Rz/U)))
print("G4: S'(v), z S'(z), |h1|, |h2| =", s2.real.mid().str(6), zs3.mid().str(6),
      abs(h1).mid().str(6), abs(h2).mid().str(6))
def f_at(c,t):
    # Constant term at c, t has exact zero constant term.
    co=[C(0) for i in range(9)]
    for a in reversed(p):
        co=[c*co[0]+a]+[c*co[j]+co[j-1] for j in range(1,9)]
    s=Series([0])
    for j in reversed(range(9)):
        err=R('7e-13')/(R('1.8')-abs(c))**j
        s=s*t+co[j]+C(b(err),b(err))
    return s
w=Series([0,1])
t=z*(w.exp()-1)
for c in [z,v,u]:
    t=Q*f_at(c,t)**2
    t[0]=0
H=f_at(C(0),t/Q)-1
ell=Series([H[k+2]/H[2] for k in range(7)]).log()
print("log jets", [ell[i] for i in range(1,7)])
assert abs(ell[1].imag)>R("1.5")
centers=[(28615,15245),(6266,2809),(5380,-20269),(29915,-42194),
         (87581,-45981),(183646,4475)]
for j,(a,b0) in enumerate(centers,1):
    assert abs(ell[j]-C(a,b0)/10000)<R('.002')
    assert abs(ell[j])<50
assert R(10)**146*1000**2*R('.56')**1000<R('1e-99')
assert 51*sum(R(m)/1000**j for j,m in enumerate([0,10,60,240,600,720]))<R('.52')
def check_rank(M):
    x=u/abs(z)
    y=v/abs(z)
    t=v/u
    unit=z/abs(z)
    Z=[C(0,z.arg()*j).exp() for j in range(M)]
    for j in range(1,M):
        assert abs(Z[j].imag)>R('.00001')
    assert R(640)*2**(-26)<R('.00001')
    A=[Z[j]-x**j for j in range(M)]
    D=[x**j-y**j for j in range(M)]
    # Determinant after eliminating the two real columns and clearing 1-t^h.
    # D0 + t^h D1 + Im((y*conj(unit))^h U).
    T=[t**j for j in range(3001)]
    Y=[abs(y)**j for j in range(3001)]
    V=[(y*unit.conjugate())**j for j in range(81)]
    count=0
    for k in range(1,26):
        for m in range(k+1,M):
            c=(A[k]*A[m].conjugate()).imag
            e=D[k]*A[m].conjugate()-D[m]*A[k].conjugate()
            d=-c-e.imag
            def exclude(l,r):
                if l>r:return
                a0=c+d*T[l]
                a1=c+d*T[r] if r<3001 else c
                err=Y[l]*abs(e)
                if (a0>err and a1>err) or (a0 < -err and a1 < -err):return
                if r>=3001:
                    assert abs(c)>abs(d)*abs(T[l])+err, (k,m,l,c,d)
                    return
                if l==r:
                    assert l<len(V) and abs(a0+(V[l]*e).imag)>0, (k,m,l,c,d,a0,err)
                    return
                h=l+2*((r-l)//4)
                exclude(l,h)
                exclude(h+2,r)
            for l in [1,2]:
                exclude(l,2998+l)
                exclude(3000 if l==2 else 2999,3001)
            count+=1
    print("four-column range PASS",M,count)
check_rank(1000)
