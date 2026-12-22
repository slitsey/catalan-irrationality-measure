"""Rational sign margins, interpolation constants, and small monodromy controls."""
from fractions import Fraction as Q
from math import factorial,prod
from itertools import product,permutations
assert __debug__
def rat(x):return Q(str(x))
def interp(r):
    return Q(r,125-r)*prod(Q(j*j+r*r,125**2-j*j) for j in range(1,49))
assert interp(1)<Q(3,10**80) and interp(5)<Q(6,10**75)
r=Q(43,10)
assert prod(1+r*r/(j*j) for j in range(1,49))*(1+2*Q(121,100)*r*sum(Q(1,j) for j in range(1,49)))<10**6
assert 26**241*10**110*242<factorial(241)*216
assert Q(1000,2**384)*Q(41,10)**97<Q(1,10**50)
q0,q1,q2=map(rat,['.033381060','.521961442','-1.060092037'])
pilo,pihi=rat('3.14159'),rat('3.14160')
# Machin and atanh with geometric remainder, no transcendental evaluations.
def odd(x,sgn):
    return sum(sgn**j*x**(2*j+1)/(2*j+1) for j in range(40))
pi=16*odd(Q(1,5),-1)-4*odd(Q(1,239),-1)
assert pilo+Q(1,10**10)<pi<pihi-Q(1,10**10)
L=10*odd(Q(1,3),1)-2*odd((32*q0-1)/(32*q0+1),1)
assert rat('3.399766')+Q(1,10**7)<L<rat('3.399767')-Q(1,10**7)
assert Q(3,10**9)/(q0-Q(3,10**9))<Q(95,10**9)
a,b=rat('15.63644'),rat('15.63647')
assert a<(q1-Q(3,10**9))/(q0+Q(3,10**9))
assert b>(q1+Q(3,10**9))/(q0-Q(3,10**9))
lo,hi=rat('3.399766'),rat('3.399767')
g0=pilo**2/hi**2*((-q2-Q(3,10**9))/(q0+Q(3,10**9))+a*a/2-b*b/lo)
g1=pihi**2/lo**2*((-q2+Q(3,10**9))/(q0-Q(3,10**9))+b*b/2-a*a/hi)
assert rat('70.09')<g0<g1<rat('70.10')
def mulimag(x,y):return x[0]*y[1]+x[1]*y[0]
def mag(z):return sum(map(abs,z))
def err(x,y,ex,ey):return ex*mag(y)+ey*mag(x)+2*ex*ey
h=tuple(map(rat,['-.000392217','-.084493714']))
dh=tuple(map(rat,['-.029507158','-.010676518']))
for name,rs,ds,eps,deps in [
 ('q',['-.086821115','-.016462855'],['1.499428305','2.316689790'],Q(3,10**9),Q(4,10**9)),
 ('delta',['80.770604','12.836770'],['-3760.880304','-2549.992118'],Q(3,10**6),Q(61,1000))]:
    r,w=tuple(map(rat,rs)),tuple(map(rat,ds))
    I=mulimag(h,r);ei=err(h,r,Q(1,10**7),eps)
    g=rat('70.095')
    N=g*I+mulimag(dh,r)+mulimag(h,w)
    en=g*ei+rat('.005')*(abs(I)+ei)+err(dh,r,Q(5,10000),eps)+err(h,w,Q(1,10**7),deps)
    print(name,'I, error, N, error',*[float(t) for t in (I,ei,N,en)])
    if name=='q':
        assert rat('.00734')<I-ei<I+ei<rat('.00735')
        assert rat('.387')<N-en<N+en<rat('.390')
        assert N-en-2*b*(I+ei)>rat('.15')
    else:
        assert -7<I-ei<I+ei<-6 and -164<N-en<N+en<-158
# Every integer factor has a common sign in the descent expansion.
for n in range(1,7):
    counts=[0]*(2**(n-1))
    for p in permutations(range(n)):
        counts[sum((p[i]>p[i+1])<<i for i in range(n-1))]+=1
    assert min(counts)>0
    for k in product([-1,0,1,2],repeat=n-1):
        a=b=0
        for mask,c in enumerate(counts):
            inds=[i+1 for i in range(n-1) if mask>>i&1]
            a+=c*prod((0 if mask>>i&1 else 1)-x for i,x in enumerate(k))
            b+=factorial(n)//prod(factorial(y-x) for x,y in zip([0]+inds,inds+[n]))*prod(-k[j-1] for j in inds)
        assert a==b and a
        if n==2:assert a==1-2*k[0]
# A free first response can cancel the log constant without killing the pole.
def multiply(a,b):
    return (a[0]*b[0]-a[1]*b[1], mulimag(a,b))
h,dh,r,g=(2,-3),(5,7),(1,2),Q(7,3)
ratio=multiply(dh,(Q(2,13),Q(3,13)))
w=multiply((-g-ratio[0],-ratio[1]),r)
I=mulimag(h,r)
assert I!=0 and g*I+mulimag(dh,r)+mulimag(h,w)==0

# Solve V=x exp(V)+y exp(-V) directly, testing both signs in (18).
# The coordinate (i,j) records x^i y^j. Test cancellations and an extra jump.
cutoff=8
def convolution(a,b):
    out={}
    for (i,j),v in a.items():
        for (l,m),w in b.items():
            if i+j+l+m<=cutoff:
                key=(i+l,j+m)
                out[key]=out.get(key,0)+v*w
    return out
V={}
for _ in range(cutoff):
    power={(0,0):Q(1)}
    rhs={}
    for d in range(cutoff):
        for (i,j),v in power.items():
            for key,s in [((i+1,j),1),((i,j+1),-1)]:
                if sum(key)<=cutoff:
                    rhs[key]=rhs.get(key,0)+s**d*v/factorial(d)
        power=convolution(power,V)
    V=rhs
for m in range(1,cutoff+1):
    for i in range(m+1):
        j=m-i
        assert V[i,j]==Q((i-j)**(m-1),factorial(i)*factorial(j))
        if i==j and m<cutoff:
            assert V[i,j]==0 and V[i+1,j]!=0
print('PASS rational sign, cancellation, descent and signed inversion controls')
