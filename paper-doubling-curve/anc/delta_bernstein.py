# ADD-A: s7 certificate of MID PROOF.md with the repaired scale-field constant (only changes marked ADD-A).

from math import comb
from functools import lru_cache

unit = 10**30
def ceildiv(t, u):
    return -((-t)//u)

def mass(a):
    return sum(map(abs, a.values()))

# An expansion is a dictionary of integer coefficients and an integer cost.
# The common denominator is unit.
class Poly:
    def __init__(self, a, e=0):
        self.a, self.e = a, e
    def __neg__(self):
        return Poly({ij:-v for ij,v in self.a.items()}, self.e)
    def __add__(self, q):
        q = lift(q)
        a = self.a.copy()
        for ij,v in q.a.items():
            a[ij] = a.get(ij,0)+v
        return Poly(a,self.e+q.e)
    __radd__ = __add__
    def __sub__(self,q):
        return self+(-lift(q))
    def __rsub__(self,q):
        return (-self)+q
    def __mul__(self,q):
        q = lift(q)
        a,b = self.a,q.a
        d = {}
        for (i,j),v in a.items():
            for (k,l),w in b.items():
                z = v*w
                for I in (i+k,abs(i-k)):
                    for J in (j+l,abs(j-l)):
                        d[I,J] = d.get((I,J),0)+z
        f = 4*(self.e*(mass(b)+q.e)+q.e*mass(a))
        return retain(d,f,4*unit)
    __rmul__ = __mul__
    def __pow__(self,n):
        z = lift(1)
        for _ in range(n):
            z = z*self
        return z
    def __truediv__(self,q):
        if type(q) == int and q > 0:
            return retain(self.a,self.e,q)
        return self*inverse(lift(q))
    def __rtruediv__(self,q):
        return lift(q)*inverse(self)

def lift(v):
    return v if isinstance(v,Poly) else Poly({(0,0):v*unit})

def dec(s):
    a,b = s.split('.')
    return Poly({(0,0):int((a or '0')+b)*10**(30-len(b))})

def retain(d,f,h):
    a = {}
    for (i,j),v in d.items():
        w = (abs(v)//h if i<=22 and j<=16 else 0)
        f += abs(v)-h*w
        if w:
            a[i,j] = w if v>0 else -w
    return Poly(a,ceildiv(f,h))

def inverse(p):
    r = Poly({(0,0):unit**2//mass(p.a)})
    for _ in range(9):
        r = Poly((r*(2-r*p)).a)
    u = 1-r*p
    d = mass(u.a)+u.e
    assert 2*d < unit
    return Poly(r.a,ceildiv(mass(r.a)*d,unit-d))

def exp(v):
    assert mass(v.a)+v.e < 4*unit
    h = lift(1)
    for i in range(38,0,-1):
        h = 1+v*h/i
    return Poly(h.a,h.e+10**10)

def W(v):
    t = v/(2-v)
    assert 100*(mass(t.a)+t.e) < 45*unit
    h = lift(1)/65
    u = t*t
    for i in range(31,-1,-1):
        h = lift(1)/(2*i+1)+u*h
    h = 2*t*h
    return Poly(h.a,h.e+10**9)

def cosh(v):
    return (exp(v)+exp(-v))/2

def sinh(v):
    return (exp(v)-exp(-v))/2

def tanh(v):
    return sinh(v)/cosh(v)

def choose(i,k):
    return comb(i,k) if 0 <= k <= i else 0

@lru_cache(None)
def row(i,k):
    return sum((-1)**(i-v)*comb(2*i,2*v)*choose(64-i,k-v)
               for v in range(i+1))

# The first argument is the common lower bound in thousandths.
def claim(m,*expressions):
    for f in expressions:
        e = f.e + sum(abs(v) for (i,j),v in f.a.items() if i>10 or j>8)
        for k in range(65):
            a = [sum(f.a.get((i,j),0)*row(i,k) for i in range(11))
                 for j in range(9)]
            for h in range(65):
                v = sum(a[j]*row(j,h) for j in range(9))
                assert v > (e+m*(unit//1000))*comb(64,k)*comb(64,h)

x = Poly({(0,0):unit//2,(1,0):unit//2})
y = Poly({(0,0):unit//2,(0,1):unit//2})
n = (8-5*x)/12
b,c = 1-n,(1+n)/2
lo,hi = dec('1.81')-dec('.172')*x+dec('.312')*x**2, dec('1.86')-dec('.173')*x+dec('.704')*x**2
j = dec('.14')*x**6

def profile(L,side):
    l,q = exp(-n*L),exp(-L)
    r,A = 1-l,(1+l)*q/(n*l)
    s = b*c*l**2*(1-j/2)**2
    M = l**2/(dec('.64')*(1-l**2))
    f = exp(n*(j*l/2-W(l)))
    T = l*n/(1+l)*(1/r+l/2*(b/dec('.75')+c*j))*f
    u = (q+T)/2
    def P(v):
        return s*(v/(1-l*v)+M*v)
    def gap(v):
        return s*((1+M)*v/6+l*v**2/4)
    den = 1-q-l*(l*c-T)
    m = (l*b*(A-l/r)+l*(l*c*P(r)-T*P(u)+l*b*gap(r)
                         -(T-q*(1-j))*j))/den
    if side == -1:
        z = (b*(W(l)/l-1)+l*c*j/2+T*P(u)/2
             -l*c*s*((1+M)*(dec('.5')-l/3)+l*(dec('.5')-2*l/3+l**2/4))
             -l*b*s*(1+M)*(dec('.5')-l/3)/6)
        claim(4,A-exp(z))
    elif side == 1:
        claim(4,1+m/2+(1-j/2)*s*((1+M)/3+l/4+l**2/5+l**3/6)-A)
    else:
        claim(5,l-dec('.28'),dec('.62')-l,dec('.8')-(1-l+l**2))
        claim(60,l*c-q,c-n/(1+l)*(1/r+A-1)*f,l*c-T)
        claim(16,T-q,r-u)
        claim(60,den,m+j)
    return l,q,u,m

profile(lo,-1)
profile(hi,1)
L = lo+y*(hi-lo)
l,q,u,m = profile(L,0)
i = n*(1-m/(1+l))
g,G = n*(1-l*(b/(1-l*u)+c*j)/(1+l)),n*(1+j/(1+l))
t,T = -W(-G*l)/G,-W(-g*l)/g
e,E = l*(exp(t)-1),l*(exp(T)-1)
a,A = W(g*e)/g,W(G*E)/G
H,J = l*exp(t)/(1-g*e),l*exp(T)/(1-G*E)
U,V = 2*L-T,2*L-t
mu,mu1 = n/tanh(n*V/2),n/tanh(n*U/2)
R = 1/q-1
B,B1 = R*(mu-i),R*(mu1-g)
F,F1 = ((mu-i)/q-1+i)/J-G,((mu1-g)/q-1+g)/H-g
K,K1 = F+1-2*mu1,F1+1-2*mu
hs = (mu*V-2)/n**2

@lru_cache(None)
def P(u):
    return (cosh(n*u)-1)/n**2

@lru_cache(None)
def Q(u):
    return sinh(n*u)/n

@lru_cache(None)
def Z(u):
    return (Q(u)-u)/n**2

ac,AC = P(U)+R*P(t)-P(A)/(q*H),P(V)+R*P(T)-P(a)/(q*J)
gc,GC = R*t+a/(q*J)-V,R*T+A/(q*H)-U
bc,BC = 1/(q*J)-2,1/(q*H)-2
O,O1 = Z(U)-R*Z(T)-Z(A)/(q*H),Z(V)-R*Z(t)-Z(a)/(q*J)
Os = Z(V)+R*Z(T)+Z(A)/(q*H)
vc,VC = Q(a)+F*P(a)-B1*P(T),Q(A)+F1*P(A)-B*P(t)
Vs = B1*Z(T)+F1*Z(A)+P(A)
claim(12,g,i-g,1-G,1-G*E)
claim(40,t,a,t-A,U-A)
claim(650,B,F,K,ac,1-n*J)

r1,r2,r4 = (q*J)**2,(q*J*l*exp(-a))**2,l**4
beta = r1*l**2-r2
S0 = q**2+(r1+r2+r4*beta)/(1-r4)
S1 = (r1*(1+r4)+2*r2+2*beta*r4*(2-r4))/(1-r4)**2
ss = (1-n**2)*S0/(2*(1-S0))
ps = (n/tanh(n*L)+L*n**2)*S0
uk = 1/(1-l**2)+G*l
kt = 1+T*(1+J*(G+ps))
zc = (1-n**2)*S0+(1-n**2+2*ss)*S1*kt
rc = ss*(2+(i/n)**2)   # ADD-A repair: R_c' = s_*(2+i_+^2/n^2)
claim(20,g-n/2)        # ADD-A: c=4i/n>=2 via i>=g_->=n/2
claim(27,vc,1-S0,1-ps)
claim(1000,2-T*(J*(uk+ps)-1),2-A*(uk+ps))

kp,kn = dec('.329')*(1-x)**4,dec('.105')*x**3
b1 = n**2/L
z0 = n/L-(kp-kn)*b1
b0,bs = z0-n**2,dec('.18')*(1-x)**4+dec('.082')
p0,pu = dec('.36')*(1-x)**4+dec('.57')*x+dec('.48')*x**5,dec('.087')*x**4
p1,pm = dec('1.42')-dec('.62')*x+dec('.45')*x**2,dec('1.09')-dec('.91')*x
X0 = dec('.052')+dec('.041')*x+dec('.085')*x**2+dec('.188')*x**6
X1 = dec('.061')+dec('.082')*x+dec('.125')*x**4
eta0 = 1-S0-zc*P(T)
claim(10,O,bs-b0,bs+b0,z0,p0-pu)
claim(5,X0*eta0-S0*z0-zc*(1+Q(T)*p0+P(T)*bs)-(kp+kn)*rc)
claim(1,X1*eta0-S0*b1-zc*(Q(T)*p1+P(T)*b1)-rc)
print('ADD-A: repaired (20a),(20b) and g-n/2 certified', flush=True)
claim(4600,ac*eta0-zc*Q(T)*Os)
claim(200,ac*p0-GC-kp*BC+kn*bc-b0*O-bs*(O1-O)-Os*X0)
claim(150,ac*pu+gc+kp*bc-kn*BC+b0*O-bs*(O1-O)-Os*X0)
claim(350,ac*p1-BC+b1*O-Os*X1)
claim(400,bc-b1*O1-Os*X1-pm*AC)
claim(17,kp*K-kn*K1+B*t+F*a-pu*VC-z0*hs-bs*Vs-X0*(Vs+hs))
claim(400,K-X1*(Vs+hs))

D = T+A
ml,mh = l*exp(t*(1-G)),l*exp(T*(1-g))
cm,cq,cb = (1-g)*exp(D),(1-g)*exp(q*D),(1-g)*(exp(D)-1)/D
d0 = dec('.309')+dec('.08')*x**2
ds,dm = 1/q-(1-d0)/ml,1/q-1/ml
pv = (cm+cq/ds)/(ds-1-2/ds)
eta = (G**2-g**2)/2+ss
den = dm-q-mh-J*cm/2
pp = J*cm*(1+eta/(1-G))/den
claim(11,(n**2+g**2)/2-ss,1-G*Q(T))
claim(1000,dm-2,den)
claim(16,d0*ds-pv-(2*pv+cq)/ds-cb)
e0,e1 = bs+X0,b1+X1
v0,V0 = t-p0*P(T)-e0*Z(T),T+pu*P(T)+e0*Z(T)
v1,V1 = pm*P(t)-e1*Z(T),p1*P(T)+e1*Z(T)
ym = 1+v0-p0*Q(T)-e0*P(T)
claim(16,v0,v1,ym)
y0 = 1+V0*J/(t+a)+pu*Q(T)+e0*P(T)
y1 = V1*J/(t+a)+p1*Q(T)+e1*P(T)
zv = p0*(cosh(n*T)+G*Q(T))-g+e0*(Q(T)+G*P(T))+V0*eta*J
z1 = e1*(Q(T)+G*P(T))+V1*eta*J
cost = (y0*pp/dec('5.43')+(kp+kn)*q*pp)/(1-G)
spec = (1-d0)*ym-d0*cost-(kp*mh-kn*ml)/q
claim(86,spec)
claim(140,spec-d0*zv/(1-G))
claim(1870,ml/q-e1*P(T)-d0*((z1+y1*pp/dec('5.43')+q*pp)/(1-G)
                              +e1*P(T)*D*(1+pp/2)))
