from fractions import Fraction as F
from pathlib import Path
from math import cos,pi,comb
from cmath import sqrt
import json
anc=Path(__file__).resolve().parent
h=[F(int(v),10**94) for v in json.loads((anc/'tmp120.json').read_text())[0]][:81]
dh=[k*v for k,v in enumerate(h)][1:]
def ev(h,z):
 v=0
 for k in h[::-1]:v=v*z+k
 return v
def curve(x):
 z=2j*(1+1j*x)/(1-1j*x)
 out=[z]
 for i in range(4):
  z=sqrt(ev(hf,z))
  if i==0 and z.imag>0:z=-z
  if i==1 and z.imag<0:z=-z
  out.append(z)
 return out
hf=list(map(float,h))
n=128
nodes=[curve(cos(pi*(j+.5)/n)) for j in range(n)]
S=10**42
def poly(a):
 a=[(round(z.real*S),round(z.imag*S)) for z in a]
 return a[:0:-1]+a
def const(r):return [(round(r*S),0)]
def add(p,q,sign=1):
 if len(q)>len(p):return add([(0,0)]*((len(q)-len(p))//2)+p+[(0,0)]*((len(q)-len(p))//2),q,sign)
 r=p[:]
 m=(len(p)-len(q))//2
 for j,(a,b) in enumerate(q):r[m+j]=(r[m+j][0]+sign*a,r[m+j][1]+sign*b)
 return r
def mul(p,q):
 r=[0]*(len(p)+len(q)-1)
 s=r[:]
 for i,(a,b) in enumerate(p):
  for j,(c,d) in enumerate(q):
   r[i+j]+=a*c-b*d
   s[i+j]+=a*d+b*c
 return [(a//S,b//S) for a,b in zip(r,s)]
def norm(p):return sum(abs(x)+abs(y) for x,y in p)
def sq(p):return mul(p,[(a,-b) for a,b in p])
def compose(h,p,R):
 a=const(0)
 err=F(0)
 for c in h[::-1]:
  a=add(mul(a,p),const(c))
  k=max(0,len(a)//2-100)
  err=err*R+F(2*norm(a[:k])+2*len(a)+1,S)
  if k:a=a[k:-k]
 return a,err
def dct(values,m=42):
 return poly([sum(v*cos(pi*(j+.5)*k/n) for j,v in enumerate(values))/n for k in range(m+1)])
P=[dct(v) for v in zip(*nodes)]
def bern(p,N,l=-1,r=1):
 m=len(p)//2
 a,b=[1],[l,r-l]
 w=[0]*(m+1)
 for k in range(m+1):
  for j,x in enumerate(a):w[j]+=x*p[m+k][0]*(2 if k else 1)
  a,b=b,[2*(r-l)*x+2*l*y-z for x,y,z in zip([0]+b,b+[0],a+[0,0])]
 vals=[sum(F(w[j]*comb(i,j),comb(N,j)*S) for j in range(min(m,i)+1)) for i in range(N+1)]
 return min(vals),max(vals)
def bounds(p,lo,hi):
 m=len(p)//2
 r=norm(p)-abs(p[m][0])
 assert F(lo)*S<p[m][0]-r and p[m][0]+r<F(hi)*S
def integral(p):
 m=len(p)//2
 return 2*sum(F(a,S*(1-(k-m)**2)) for k,(a,b) in enumerate(p) if (k-m)%2==0)
wh=[F(int(v),10**94) for v in json.loads((anc/'w4.json').read_text())]
wf=list(map(float,wh))
df=list(map(float,dh))
def basevalues(row):
 w=ev(wf,(row[-1]-.56)/.33)
 r=[w]
 for i in [3,2,1]:
  w=(-.1596284403825-2*row[i+1]*w)/ev(df,row[i])
  r.append(w)
 return [2*row[1]*w/ev(df,row[0])]+r
B,W4,W3,W2,W1=[dct(z,50) for z in zip(*map(basevalues,nodes))]
Ws=[None,W1,W2,W3,W4]
local=mul(add(P[4],const(F('.56')),-1),const(F(100,33)))
p=sq(B)
g=poly([.25,0,-.125])
val=0
for k in range(9):
 val+=integral(p)/2
 p=mul(p,g)
def check():
 D=[]
 assert norm(add(mul(P[0],poly([1,-.5j])),poly([2j,-1]),-1))*10**12<S
 for i in range(4):
  rad=F(['2.001','1.643','.94','.92'][i])
  vv,ee=compose(h,P[i],rad)
  assert ee+F(norm(add(mul(P[i+1],P[i+1]),vv,-1)),S)<F('1e-9')
  dd,de=compose(dh,P[i],rad)
  D.append(dd)
  assert de<F('1e-8')
  if i:bounds(sq(dd),'0','.531')
  if i<2:
   l,r=bern(sq(P[i+1]),240)
   assert l>F(['.6319','.387'][i]) and r<F(['2.6943','.8766'][i])
  else:bounds(sq(P[i+1]),'.1641',['.837','.458'][i-2])
  if i:
   assert norm(add(add(mul(D[i],Ws[i]),const(F('.1596284403825'))),mul(mul(const(2),P[i+1]),Ws[i+1])))*10**9<S
 assert sum(a for a,b in P[1])>S
 for i in [2,3,4]:
  bounds([(b,0) if i==2 else (a,0) for a,b in P[i]],'.30','2')
 bounds(sq(add(P[4],const(F('.56')),-1)),'-1','.091')
 for r,c in [('2','1.63'),('1.65','.725'),('.94','.278')]:
  assert sum(i*(i-1)*abs(v)*F(r)**(i-2) for i,v in enumerate(h[2:],2))<F(c)
 for ww,bnd in zip([B,W1,W2,W3,W4],['43','5.68','1.12','.277','.243']):bounds(sq(ww),'-1',bnd)
 assert norm(add(mul(B,D[0]),mul(mul(const(2),P[1]),W1),-1))*10**7<S
 rr,ee=compose(wh[:40],local,F('.92'))
 assert F(norm(add(rr,W4,-1)),S)+ee+sum(map(abs,wh[40:]))<F('1e-8')
 assert (val+integral(p))*2/F('3.14')<F('24.09')
 print('PASS circle')
 return D
D=check()

# Scalar envelopes for the angular density and the third moment
xs=[cos(pi*(j+.5)/n) for j in range(n)]
rs=[abs(row[1]) for row in nodes]
ds=[abs(ev(df,row[0])) for row in nodes]
ws=[4*r*((r+.004)/2)**16/(pi*d*(1+x*x)) for r,d,x in zip(rs,ds,xs)]
R0,Dabs,J,J3,J1=[dct(vals,64) for vals in [rs,ds,ws,[w*2/(2-r-.004) for r,w in zip(rs,ws)],[1.3*w/(abs(row[1]-1.3)-.004) for row,w in zip(nodes,ws)]]]
def power(p,n):
 a=const(1)
 for j in range(n):a=mul(a,p)
 return a
def defect(p,q):return norm(add(p,q,-1))/S
def scale(p,x):return mul(p,const(F(x)))
T=poly([1.5,0,.25])
def plus(p,x):return add(p,const(F(x)))
print('r,d',defect(sq(R0),sq(P[1])),defect(sq(Dabs),sq(D[0])))
print('j',defect(mul(mul(J,T),Dabs),scale(mul(R0,power(scale(plus(R0,'.004'),'.5'),16)),4/pi)))
print('j3',defect(mul(J3,plus(scale(R0,-1),'1.996')),scale(J,2)))
print('integrals',*[float(integral(f)) for f in [J,J3,J1]])
print('bounds',list(map(float,bern(J,320))),list(map(float,bern(Dabs,320))))
Im=[(-b,0) for a,b in P[1]]
Re=[(a,0) for a,b in P[1]]
Jd=dct([abs(row[1]-1.3) for row in nodes],64)
print('d1 res',defect(sq(Jd),sq(plus(P[1],'-1.3'))),defect(mul(J1,plus(Jd,'-.004')),scale(J,'1.3')))
def seg(p,l,r):
 return list(map(float,bern(p,180,F(l),F(r))))
def primitive(p):
 m=len(p)//2
 a=[0]*(m+2)
 a[1]=F(p[m][0])
 for k in range(1,m+1):
  a[k+1]+=F(p[m+k][0],k+1)
  if k>1:a[k-1]-=F(p[m+k][0],k-1)
 return lambda x:sum(j*b for j,b in zip(a,chebs(x,len(a))))/S
def chebs(x,n):
 a,b=1,x
 for k in range(n):
  yield a
  a,b=b,2*x*b-a
for f in [J,J1]:
 I=primitive(f)
 print('partial',float(I(F('.5'))-I(-1)),float(I(1)-I(-1)))
print(seg(Im,-1,'.5'),seg(Re,'.5',1),seg(Jd,-1,1),seg(R0,'0',1))
for z0,k in [('.5','.86'),('.85','.97')]:
 print(seg(add(Im,scale(poly([1,-.5]),k),-1),z0,1))
def scalar_checks():
 def positive(p,l,r,threshold):
  assert bern(p,180,F(l),F(r))[0]>F(threshold)
 assert bern(J,320)[0]>0 and bern(J,320)[1]<F('.03030')
 assert bern(Dabs,320)[0]>F('.6003')
 positive(R0,-1,1,'.79')
 positive(Jd,-1,1,'.34')
 positive(R0,0,1,'1.21')
 positive(Im,-1,'.5','.437')
 positive(Re,'.5',1,'1.41')
 for z0,k in [('.5','.86'),('.85','.97')]:
  positive(add(Im,scale(poly([1,-.5]),k),-1),z0,1,'-.0000001')
 def close(p,q,eps):
  assert F(norm(add(p,q,-1)),S)<F(eps)
 close(sq(R0),sq(P[1]),'1e-9')
 close(sq(Dabs),sq(D[0]),'1e-8')
 close(sq(Jd),sq(plus(P[1],'-1.3')),'1e-9')
 close(mul(mul(J,T),Dabs),scale(mul(R0,power(scale(plus(R0,'.004'),'.5'),16)),F(4)/F('3.14159265358979')),'1e-10')
 close(mul(J3,plus(scale(R0,-1),'1.996')),scale(J,2),'1e-10')
 close(mul(J1,plus(Jd,'-.004')),scale(J,'1.3'),'1e-10')
 for f,c in [(J,'.015516'),(J3,'.072691'),(J1,'.052292')]:
  assert integral(f)<F(c)
 assert primitive(J)(F('.5'))-primitive(J)(-1)<F('.002941')
 assert primitive(J1)(F('.5'))-primitive(J1)(-1)>F('.007193')
 print('PASS moments')
scalar_checks()
