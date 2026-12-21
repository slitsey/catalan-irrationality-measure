"""Theorem 8 (Subsection 4.3 of the paper): exact integer and rational checks
of every finite inequality in the proof at Lubinsky's angle.

No complex root finder is used.
Run: python -I lubinsky_rational.py > lubinsky_rational.out
"""
from math import isqrt
import os
import sys

_libs = os.environ.get("ANC_PYLIBS")
if _libs:
    sys.path.insert(0, _libs)

from flint import fmpq as Q

def mul(a,b):
    x,y=a
    v,w=b
    return x*v-y*w,x*w+y*v

def add(a,b):
    return a[0]+b[0],a[1]+b[1]

def scale(s,a):
    return s*a[0],s*a[1]

def sq(a):
    return a[0]**2+a[1]**2

def nearest(a,b):
    return (2*a+b)//(2*b)

def evaluate(f,z):
    v=(0,0)
    for c in reversed(f):
        v=add(mul(v,z),c)
    return v

r=Q(46,100)
s=Q(9,10)
H=10**16
w=(9923058351781826,1238108616855953)
# Machin's formula and two alternating Taylor enclosures
def atan_bounds(b):
    x=sum(Q((-1)**j,(2*j+1)*b**(2*j+1)) for j in range(20))
    return x,x+Q(1,41*b**41)

al,ah=atan_bounds(5)
bl,bh=atan_bounds(239)
D=10**20
v=isqrt(5*D**2)
lo=4*(16*al-4*bh)/(99+Q(v+1,D))
hi=4*(16*ah-4*bl)/(99+Q(v,D))
def trig_bound(x,k,n):
    term=x**k
    acc=term
    for j in range(1,n+1):
        term=-term*x*x/((2*j+k)*(2*j+k-1))
        acc+=term
    return acc

assert 0<lo<hi<Q(1,7)
assert w[0]-1 < H*trig_bound(hi,0,9) < H*trig_bound(lo,0,10) < w[0]+1
assert w[1]-1 < H*trig_bound(lo,1,9) < H*trig_bound(hi,1,10) < w[1]+1
assert sum(s**j/j**2 for j in range(1,81))+s**81/((1-s)*81**2)<Q(131,100)
assert Q(91,10)*Q(131,100)+13*s**13/((1-s)*13**2)+s**26/(3*(1-s))+13*s**50/(1-s)<14
assert Q(272,100)**14*(r/s)**41/(1-r/s)<Q(4,10**6)

# P[j] = rounded scaled coefficient times L
L=10**12
wp=[(1,0)]
for _ in range(80):
    wp.append(mul(wp[-1],w))
P=[(L,0)]
for j in range(1,41):
    a,b=wp[j]
    den=(H**j-a,-b)
    top=mul(mul(P[-1],wp[2*j-1]),(den[0],-den[1]))
    P.append(tuple(nearest(46*x,100*H**(j-1)*sq(den)) for x in top))
assert max(map(sq,P))< (10*L)**2
f=P[:]
for n,cap in enumerate([42,13,15,68,2170]):
    norm=sum(isqrt(sq(x))+1 for x in f)
    print("squarings",n,"norm below",norm*100//L+1,"hundredths")
    assert norm<cap*L
    if n==4:
        assert isqrt(sq(f[2]))>1290*L
        break
    g=[(0,0)]*41
    for i,a in enumerate(f):
        for j in range(i%2,41,2):
            k=(i+j)//2
            g[k]=add(g[k],scale((-1)**i,mul(a,f[j])))
    f,L=g,L**2

E=Q(1,10**5)
for l in (42,13,15,68):
    E*=2*l+E
assert E<100
print("fourth error below",int(E)+1)
p=[scale(Q(1,10**12),a) for a in P]
for a,b in [(-299076,145052),(-269527,306036)]:
    z=(Q(a,10**6),Q(b,10**6))
    x=scale(1/r,z)
    value=evaluate(p,x)
    deriv=evaluate([scale(k/r,p[k]) for k in range(1,41)],x)
    assert sq(value)<Q(1,10**5)**2
    assert sq(deriv)>Q(13,10)**2
    print("center",a,b,"linear estimate passed")
R=Q(409,1000)
assert sum(k*(k-1)*Q(1+isqrt(sq(P[k])),10**12)*R**(k-2)/r**k for k in range(2,41))<2000
print("PASS")
