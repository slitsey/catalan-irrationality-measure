"""Exact polynomial identities behind Lemma D.1 (energy identity and
moving gap moments) and the expansions in the proofs of Propositions
B.6, B.7 and B.8
of 'The Feigenbaum fixed point at the ends of its parameters'.
Requires python-flint. If it is not importable, set the environment variable
ANC_PYLIBS to a directory containing it. Run: python -B edge_identities.py"""
import os, sys
try:
    import flint
except ImportError:
    sys.path.insert(0, os.environ.get('ANC_PYLIBS', ''))
from flint import fmpq as Q, fmpq_poly as Poly
if not __debug__:
    raise RuntimeError('Enable assertions')
x=Poly([0,1])
D=lambda p:p.derivative()
for i in range(1,8):
    f=x**(i+1)+Q(2-i,4)*x + x**4
    W=1+x+x**i
    ell=x**3-Q(i,3)*x+1
    c=Q(3,4)+x**i-Q(1,7)*x
    k=Q(2*i-7,5)
    m=f-D(f)
    d=D(c); E=D(ell)
    A=W*(2*c-c**2)+D(W)*c+3*W*d
    B=W*(1-c)*d+D(W*d)
    L=W*(D(m)**2-D(m-c*f+k*ell)**2)
    R=A*D(f)**2+2*D(f)*(B*f-k*(D(W*E)+(1-c)*W*E))-W*(d*f-k*E)**2
    edge=W*(-c*D(f)**2-2*d*f*D(f)+2*k*E*D(f))
    assert L==R+D(edge)
    a=Q(i,10);r=Q(i+1,3);p=Q(1,i+2);j=Q(3,i+1)
    y,z=Q(i+1,5),Q(2-i,9);e=Q(1,3)-p/r
    fL=y/r+k*e
    mL=z-(1-p)*y+k*j
    assert mL-(y-z)==(p-2)*y+2*z+j*k
    assert z-a*(fL-mL)==-a*(1/r+1-p)*y+(1+a)*z+a*(j-e)*k
print('Full energy and both moving moments PASS')
for r in (Q(-1), Q(2),Q(-5,3), Q(7,8)):
    eta=x+r*x*x
    v=eta-x**2-(4*r+Q(1,4)+r*r)*x**3
    K=lambda z: z+z**2*(Q(1,2)+eta/4)+z**3/4
    assert (K(-eta)+K(v))%(x**4)==(Q(1,4)-(r+1)**2)*x**3
print('Negative-edge cubic cancellation PASS')
# Clear D0 - h*b in the two rational expansions of sections 36-37.
# The residual coefficients are polynomials of degree at most four in z.
for n in range(-3,5):
    z=Q(n,3)
    for v,expected,degree in ((z*x, (2*z-z*z/2)*x**2,3),
                               (z*x**2, (2*z-Q(1,2))*x**3,4)):
        b=1-x+v
        D0=1+b
        numerator=x*b*D0
        denominator=D0-x*b
        lower=(1-b)*D0/2+(1-x)*D0**2*v/4
        assert (numerator-(lower+expected)*denominator)%(x**degree)==0
    assert 2*z-Q(1,2)-z*z-Q(1,4)==Q(1,4)-(z-1)**2
print('Real Schwarzian endpoint comparison PASS')
# Equation (12) and third derivative under the two projective substitutions.
one=Poly([1])
G=one-x*x
assert G==(one-(x+1)**2)+((x+1)**2-x*x)
for k in range(9):
    # Differentiate x^k (1+x)^(2-k) by keeping the power of 1+x separate.
    num=x**k
    power=2-k
    for _ in range(3):
        num=(x+1)*D(num)+power*num
        power-=1
    assert num==D(D(D(x**k))) and power==-1-k
for n in range(1,11):
    t=Q(n,7)
    z=t/(1+t)
    f=lambda v:-Q(1,2)-v*v
    # The two evaluations of the second coefficient of T(P(y)).
    coeff=(1+t)**2*(1+f(z))+t+t**2/2
    assert coeff+f(1+t)==f(t)-Q(1,2)
    psi=lambda v:v*v/(1+v*v)
    assert psi(t)<psi(t+1) and (1-z)**2*psi(t)<psi(z)
print('Stretched-coordinate equation and projective derivatives PASS')
# Model and adverse control for the logarithmic condition.
# z*exp(-z) has a visible fold for the coordinate z and an invisible one
# for its own value. Quadratic jet about 1 after dividing by exp(-1).
jet=(1+x)*(1-x+x*x/2-x**3/6)
assert jet[1]==0 and jet[2]==Q(-1,2)
assert (1+x)[1]==1
print('Readout control PASS')
