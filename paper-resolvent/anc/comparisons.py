from fractions import Fraction as F
from math import comb
from pathlib import Path
import json,sys
anc=Path(__file__).resolve().parent
H=[F(int(s),10**94) for s in json.loads((anc/'tmp120.json').read_text())[0]]
W=[F(int(s),10**94) for s in json.loads((anc/'w4.json').read_text())]
e=F('1.1e-15')
for j,c in [(2,'.0614'),(4,'.00359'),(6,'.00031'),(8,'.000031'),(9,'-.000011')]:
 assert (H[j]-F(c))*(1 if j in (4,8,9) else -1)>e
def circle():
 N=44
 d=[(j+1)*H[j+1]*2**j for j in range(N)]
 p=[0]*N
 a,b=[1],[-1,2]
 for k in range(N):
  c=sum(d[i]*d[i+k] for i in range(N-k))*(1+(k!=0))
  for i,y in enumerate(a):p[i]+=c*y
  a,b=b,[4*x-2*y-z for x,y,z in zip([0]+b,b+[0],a+[0,0])]
 def coefficient(i,n):
  return sum(p[j]*comb(i,j)/comb(n,j) for j in range(min(i+1,N)))
 low=min(coefficient(i,176) for i in range(177))
 assert low>F('.36012')
 assert coefficient(44,88)<0 or min(coefficient(i,88) for i in range(89))<0
 err=F('2e-15')*44*2**43/F('1.75')**44
 tail=(abs(H[45])+F('2e-15')/F('1.75')**45)*2**44*245
 assert err<F('1e-9') and tail<F('.000018')
 assert F('.60009')**2<F('.36012')
 print('G1',float(low),float(err),float(tail))
circle()
from math import cos, pi
from cmath import sqrt
def ev(p,x):
 y=0
 for c in p[::-1]:y=y*x+c
 return y
a=F('.3995352805235')
def sols(t):
 z=2j*t
 r=float(a)
 h=list(map(float,H))
 d=[j*c for j,c in enumerate(h)][1:]
 u=sqrt(ev(h,z))
 X=(r*u-.56)/.33
 return X,-r*r/ev(d,-r*z)+(-r-2*u*ev(list(map(float,W)),X))/ev(d,z)
def proposal(n):
 V=[sols(cos(pi*(j+.5)/128)) for j in range(128)]
 return [[F(round(10**9*(2 if k else 1)*sum((v[l]/1j**k).real*cos(pi*(j+.5)*k/128) for j,v in enumerate(V))/128),10**9) for k in range(n+1)] for l in [0,1]]
X,Y=proposal(26)
print('X,Y',list(map(float,X)),list(map(float,Y)))
print('Wtail',float(sum(map(abs,W[17:]))))
from math import lcm
# Laurent polynomials stored with central index len(p)//2
class L:
 def __init__(self,p,d=1):
  if type(p)!=list:p=[F(p)]
  if d==1:
   d=lcm(*(x.denominator for x in p))
   p=[int(x*d) for x in p]
  self.p,self.d=p,d
 def __add__(self,b):
  if not isinstance(b,L):b=L(b)
  n=max(len(self.p),len(b.p))
  def pad(p):
   u=[0]*((n-len(p))//2)
   return u+p+u
  d=lcm(self.d,b.d)
  return L([x*(d//self.d)+y*(d//b.d) for x,y in zip(pad(self.p),pad(b.p))],d)
 __radd__=__add__
 def __mul__(self,b):
  if not isinstance(b,L):b=L(b)
  p=[0]*(len(self.p)+len(b.p)-1)
  for i,x in enumerate(self.p):
   if x:
    for j,y in enumerate(b.p):
     if y:p[i+j]+=x*y
  return L(p,self.d*b.d)
 __rmul__=__mul__
 def norm(self):return F(sum(map(abs,self.p)),self.d)
def laurent(c):
 return L([(-1)**j*c[j]/2 for j in range(len(c)-1,0,-1)]+[c[0]]+[v/2 for v in c[1:]])
z=L([-1,0,1])
x,y=map(laurent,[X,Y])
p=F('.56')+F('.33')*x
D=[i*v for i,v in enumerate(H[:65])][1:]
d=ev(D,z)
b=ev(D,-a*z)
w=ev(W[:17],x)
res=p*p+(-a*a)*ev(H[:65],z)
res2=(y*b+a*a)*d+(a+p*w*(2/a))*b
print('residuals',float(res.norm()),float(res2.norm()))
print('h tail',float((abs(H[65])+F('2e-15')/F('1.75')**65)*2**64*345))
print('W slope',float(sum(k*abs(v)*F('1.001')**(k-1) for k,v in enumerate(W[:17]))))
print('real p min',float(F('.56')+F('.33')*(X[0]-sum(map(abs,X[2::2])))))
print('Y',float(sum(Y[::2])),float(sum(2*k*k*v for k,v in enumerate(Y[::2]))),float(y.norm()))
assert all(c>=0 for c in Y[2::2])
assert F('-.10869')<sum(Y[::2])<F('-.10868')
assert sum(2*k*k*v for k,v in enumerate(Y[::2]))<F('1.007')
assert F('.56')+F('.33')*(X[0]-sum(map(abs,X[2::2])))>F('.332')
assert res.norm()<F('1e-8') and res2.norm()<F('.000012')
assert (abs(H[65])+F('2e-15')/F('1.75')**65)*2**64*345<F('1.7e-7')
assert F('2e-15')*64*2**63/F('1.75')**64<F('1e-9')
assert sum(map(abs,W[17:]))<F('.000025')
assert sum(k*abs(v)*F('1.001')**(k-1) for k,v in enumerate(W[:17]))<F('.611')
assert sum(abs(v)*F('1.001')**k for k,v in enumerate(W[:17]))<1
print('G4 polynomial checks passed')
from math import sqrt as rt
def local(n):
 # coefficients in normalized disk
 h=[sum(float(H[k])*comb(k,j)*.56**(k-j)*.33**j for k in range(j,len(H))) for j in range(n+2)]
 u=[rt(h[0])]
 for i in range(1,n+2):u.append((h[i]-sum(u[j]*u[i-j] for j in range(1,i)))/(2*u[0]))
 c=0
 for j in range(100):c=(ev(u,c)-.56)/.33
 du=[i*v/.33 for i,v in enumerate(u)][1:]
 sec=[sum(du[k]/(k+1)*c**(k-i) for k in range(i,len(du))) for i in range(len(du))]
 print('fixed,der,sec',c,ev(du,c),sum(map(abs,sec)),sum(map(abs,du)),du[:4])
 inv=[1/du[0]]
 for i in range(1,len(du)):inv.append(-sum(du[j]*inv[i-j] for j in range(1,i+1))/du[0])
 print('inv',sum(map(abs,inv)),inv[:5])
 print('u',sum(map(abs,u)),(sum(map(abs,u[1:]))+abs(u[0]-.56))/.33)
 def prod(x,y):return [sum(x[j]*y[i-j] for j in range(max(0,i+1-len(y)),min(i+1,len(x)))) for i in range(len(x)+len(y)-1)]
 print("ideal",sum(map(abs,prod(prod(sec,sec),inv))))
 return u
U=local(108)
# exact polynomials on the local disk
def mul(x,y,n=None):
 v=[0]*(len(x)+len(y)-1 if n is None else n)
 for i,a0 in enumerate(x):
  if a0:
   for j,b0 in enumerate(y[:len(v)-i]):v[i+j]+=a0*b0
 return v
def minus(x,y):
 return [v-w for v,w in zip(x+[0]*max(0,len(y)-len(x)),y+[0]*max(0,len(x)-len(y)))]
def norm(x):return sum(map(abs,x))
N=100
S=10**15
u=[round(v*S) for v in U[:N]]
u0=[F(j,S) for j in u]
def trans(h):
 return [sum(h[k]*comb(k,j)*F('.56')**(k-j)*F('.33')**j for k in range(j,len(h))) for j in range(len(h))]
h=trans(H[:101])
dh=trans([i*v for i,v in enumerate(H[:101])][1:])
mi=[]
for i in range(N):
 mi.append(round((2*u[i]-sum(float(dh[j])*mi[i-j] for j in range(1,i+1)))/float(dh[0])))
m0=[F(j,S) for j in mi]
print('local errors',float(norm(minus(mul(u0,u0),h))),float(norm(minus(mul(m0,dh),[2*x for x in u0]))),float(abs(dh[0])-norm(dh[1:])))
print('sizes',float(norm(m0)),float(2*u0[0]-norm(u0)),float((norm(u0)-2*u0[0]+F('.56'))/F('.33')))
v=[100*j for j in u]
v[0]-=56*S
def section():
 col=mi
 den=S
 cols=[]
 for j in range(N):
  cols.append([k*S//den for k in col[:N]])
  col=mul(col,v,N)
  den*=33*S
 major=list(map(abs,mi))
 vn=sum(map(abs,v))
 tail=0
 for j in range(N):
  tail=max(tail,F(sum(map(abs,mi))*vn**j-sum(major),S*(33*S)**j))
  major=mul(major,list(map(abs,v)),N)
 assert tail<F('.000146') and norm(m0)*F(vn,33*S)**N<F('.000009')
 print('tail',float(tail),float(norm(m0)*F(vn,33*S)**N))
 return cols
C=section()
def mm(x):
 return [[sum(a*b for a,b in zip(row,col)) for row in zip(*C)] for col in x]
def jets():
 I=[[int(i==j) for i in range(N)] for j in range(N)]
 R=I
 Z=[[0]*N for j in range(N)]
 den=1
 for k in range(9):
  l=round((-0.624535)**(k-1)*10**8)*10**7
  Z=[[x*(l+S)+y*S for x,y in zip(xx,yy)] for xx,yy in zip(Z,R)]
  R=[minus([l*v for v in col],c) for col,c in zip(R,mm(R))]
  den*=l+S
  print(k,max(norm(col) for col in R)/abs(den))
 assert F(max(norm(col) for col in R),abs(den))<F(".000026")
 for j in [0,5,10,16]:
  scale=89**j
  weights=[comb(j,i)*56**(j-i)*33**i for i in range(j+1)]
  bounds=[]
  for i in range(N):
   col=[sum(w*r for w,r in zip(weights,row)) for row in zip(*Z[i:i+j+1])]
   bounds.append(F(norm(col),abs(den)*scale)+F(sum(weights[N-i:]),scale))
  assert max(bounds)<F({0:"3.063",5:"1.616",10:"1.214",16:"1.049"}[j])
  print("shift",j,float(max(bounds)))
jets()

def composition(w,n):
 den=33*S
 scale=10**94
 coeff=[int(x*scale) for x in w]
 val=[0]*n
 major=[0]*n
 total=0
 d0=1
 for x in coeff[::-1]:
  val=mul(val,v,n)
  major=mul(major,list(map(abs,v)),n)
  d0*=den
  val[0]+=x*d0
  major[0]+=abs(x)*d0
  total=total*norm(v)+abs(x)*d0
 return [F(j,scale*d0) for j in val],F(total-sum(major),scale*d0)
wcomp,wtail=composition(W,150)
rw=minus(mul(dh,W),[-2*v for v in mul(u0,wcomp)])
rw[0]+=a*a
print('forced defect',float(norm(rw)),float(wtail),float(norm(W)),float(norm(wcomp)))

assert norm(minus(mul(u0,u0),h))<F('3e-14')
assert norm(minus(mul(m0,dh),[2*x for x in u0]))<F('2e-14')
assert abs(dh[0])-norm(dh[1:])>F('.654')
assert norm(m0)<F('2.354') and 2*u0[0]-norm(u0)>F('.269')
assert norm(u0)<F('.817') and F(norm(v),33*S)<F('.88176')
assert norm(rw)<F('1e-11') and wtail<F('1e-18')
assert norm(W)<1 and norm(wcomp)<1
assert sum(i*abs(x) for i,x in enumerate(W))<1
print('PASS')
sec0=[F(x,33*S) for x in v[1:]]
print('jet bound',float(norm(mul(m0,mul(sec0,sec0)))),float(norm(sec0)),float(F(v[0],33*S)),float(F(v[1],33*S)),float(m0[0]))
assert norm(mul(m0,mul(sec0,sec0)))<F('.704')
assert norm(sec0)<F('.829')
assert F('-.053')<F(v[0],33*S)<F('-.052')
assert F('-.632')<F(v[1],33*S)<F('-.631')
assert F('-1.584')<m0[0]<F('-1.583')
print('Jet comparison passed')
# Numeric hypotheses of the audited real reductions, with slack.
assert F('.69283521')<H[0]<F('.69283522')
assert H[0]+H[1]+H[2]>F('.0121')
def value(t,j):
 return sum(v*comb(i,j)*(2 if j==2 else 1)*t**(i-j) for i,v in enumerate(H[:100]) if i>=j)
assert -value(2,1)>F('.6155') and value(2,2)>F('.021')
assert -value(2,0)<F('.631999') and value(-2,0)<F('2.695')
assert norm(H)<F('1.517')
# Convex-control example.
aa=F('.39954')
pp=1/(1+2*aa**2*(1+aa))
kk=(1-pp)/aa-pp
ll=(1-pp)**2/(aa*pp**2)
bb=((1-pp)/(aa*pp)-1)/pp
assert F('.499')<ll<F('.500') and F('.171')<bb<F('.172')
assert 1-ll/(1+bb)>F('.573')
assert F('.754')<(pp-aa**2)/(pp+kk*aa**2)<F('.755')
print('PASS real reductions and control')
