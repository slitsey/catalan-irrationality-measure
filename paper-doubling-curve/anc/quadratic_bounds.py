"""Exact rational comparisons used in Appendix C (Lemma C.1,
Lemma C.2 and Proposition C.3, for Theorem 18) of 'The Feigenbaum fixed point at
the ends of its parameters'. Standard library only. Run: python -B quadratic_bounds.py
Every decimal constant of the paper is the exact rational written here."""
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError('run without -O, the checks are assertions')
def r(num):
    return Q(num,1000)
def polyexp(x,n):
    """Lower and upper rational bounds for exp(x), 0<x<n+2."""
    term=Q(1); total=term
    for i in range(1,n+1):
        term=term*x/i; total+=term
    return total, total+term*x/(n+1)/(1-x/(n+2))
def e(l):  # the bound A <= e(l) of the proof of Lemma C.1
    return (1+l*l/(4*(1-l)))/(1-l/4)
# l < 1/sqrt(3): e(1/sqrt 3) < 1.41, using 0.578 > 1/sqrt(3) and monotonicity of e
assert 3*r(578)**2>1
assert e(r(578))<r(1410)
assert e(Q(1,2))==Q(9,7)<2*r(450)*r(1450)
assert e(r(450))<r(1240)
assert r(450)*(r(1240)+Q(45,55))/2<r(470)
assert 2*r(1450)*r(550)**2>r(450)          # 2(1+l)(1-l)^2 > l at l=.45
for i,j in [(450,434),(434,428),(428,425)]:
    assert e(r(i))<2*r(j)*(1+r(j))
b=r(425); a=r(251)
assert e(b)<r(1210)
assert b*(r(1210)+b/(1-b))<r(830)
assert polyexp(r(1660),12)[1]<Q(100,19)    # exp(1.66) < 100/19
assert polyexp(Q(83,80),11)[0]>r(2820)      # exp(83/80) > 2.82
for d in (1,2):
    affine=r(190)*(d+r(2820)*((1-Q(83,80))*d+r(1660)))
    assert affine>1+r(415)*(1-Q(5,8)+(d-Q(8,5))*Q(25,64))
assert r(190)**2<(1-b)*a**2                 # chord of .19/sqrt(R) below P_0
assert b*(1/(1-a*b)+r(210))<r(570)
assert (a*b*r(570)/(2*(1-b))+b*b/(1-b)**2)/(1-a*a-b*b)<r(800)
assert a*b*r(570)/(2*(1-a*b))+(a*a+b*b)*r(800)+b*b/(1-b*a)**2<r(460)
assert r(7783)**2/100>b*(1+b)               # .7783 > sqrt(l(1+l)) at l=.425
assert (1+b)*(r(7783)/10-b)**2<r(178)
print("Distortion, endpoint and derivative comparisons PASS")
u=r(730)/2+r(270)/3
assert u==r(455)
for t in (0,1):
    R=1-b*t
    P=r(190)+r(61)*t
    Z=r(570)+r(460)*a*t
    H=r(1210)*(b*t)**2/2
    M=b+P*Z*H/2
    V=1/R+b*t*(r(800)+1/R**2)+P*Z*(1/b+t/(2*R))
    pos=P*(r(730)+r(270)*a*t)+(r(1210)*b+P*Z)*u/2+r(680)*M+r(178)*u*V
    neg=r(680)*(P+(r(1210)*b+P*Z)/4)+M-r(270)*b*b*t
    print('x =',t,' upper',pos,' lower magnitude',neg)
    assert pos<r([672,971][t])<r(730)+r(270)*t
    assert neg<r([662,675][t])<r(680)
print("Two-sided bounds of Theorem 18 PASS")
