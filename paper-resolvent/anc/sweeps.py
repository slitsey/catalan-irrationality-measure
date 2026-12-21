"""Opposite triangular Taylor branches. All assertions use rational arithmetic."""
from pathlib import Path
from fractions import Fraction as F
from math import comb
import re,json,sys
import numpy as np
anc=Path(__file__).resolve().parent
f=[F(k) for k in re.findall(r'"([^"]+)"',(anc/'low5.js').read_text().split('const initialCoefficients = [')[1].split(']')[0])]
c=F('.69283521707339115733368')
r=F('1.4')
q=F(round(sum(f)*10**30),10**30)
Q=q*q
N=96
S=10**38
def norm(a):return sum(map(abs,a))
def mul(a,b,n=None):
 v=[0]*(len(a)+len(b)-1 if n is None else n)
 for i,x in enumerate(a[:len(v)]):
  if x:
   for j,y in enumerate(b[:len(v)-i]):v[i+j]+=x*y
 return v
def shift(f,t,h):
 return [sum(f[k]*comb(k,j)*t**(k-j)*h**j for k in range(j,len(f))) for j in range(len(f))]
def ints(v):return [round(x*S) for x in v]
assert len(f)==54 and abs(sum(v*c**i for i,v in enumerate(f)))<F('1e-21')
assert abs(q+F('.399535280523'))<F('1e-12')
a=ints([c*(1-Q)/r,Q])
b=[F(v,S) for v in ints(shift(f,Q*c,-Q*r))]
s=mul(b,b)
s[0]=0
s=ints([-x/r for x in s])
d=[j*x for j,x in enumerate(s)][1:]
M=[S*S//d[0]]
for i in range(1,N):M.append(-sum(d[j]*M[i-j] for j in range(1,i+1))//d[0])
res=mul(d,M)
res[0]-=S*S
print('branches',norm(a)/S,norm(s)/S,norm(M)/S,norm(res)/S**2)
def colset(A,v):
 t=v+[0]*(N-len(v))
 major=list(map(abs,t))
 mass=norm(v)
 tail=0
 cols=[]
 for i in range(N):
  cols.append(t)
  tail=max(tail,mass-sum(major))
  mass=(mass*norm(A)+S-1)//S
  major=[x//S for x in mul(major,list(map(abs,A)),N)]
  t=[x//S for x in mul(t,A,N)]
 assert tail*10**22<S and mass*10**22<S
 return np.array(cols,dtype=object).T
T=colset(a,[round(S/Q)])+colset(s,M)
print('q',float(q),flush=True)
assert abs(q-sum(f))<F('1e-29')
assert norm(a)<F('.576')*S and norm(s)<F('.49')*S and norm(M)<F('4.31')*S
assert norm(res)<F('1e-34')*S*S
def matnorm(A):return max(np.abs(A).sum(axis=0))
def apply_triangle(W,upper=False):
 # scaled inverse action by recursive substitution of one-sided jets
 R=np.zeros_like(W)
 ids=range(N-2,-1,-1) if upper else range(N-1)
 for i in ids:
  sl=slice(i+1,None) if upper else slice(None,i)
  v=-(W[i,sl]@R[sl,:])
  v[i]+=S*S
  R[i,:]=v//W[i,i]
 return R
H=[F(int(x),10**94) for x in json.loads((anc/'tmp120.json').read_text())[0]][:17]
x=[0]+ints([-v/r for v in H[1:]])
y=ints([j*v for j,v in enumerate(H)][1:])
rho=[S*S//y[0]]
for i in range(1,16):rho.append(-sum(y[j]*rho[i-j] for j in range(1,i+1))//y[0])
P=[rho]
for i in range(15):P.append([v//S for v in mul(P[-1],x,16)])
chi=np.array(P,dtype=object).T
read=np.array(ints([((c-1)/r)**j for j in range(N)]),dtype=object)
I=np.eye(N-1,dtype=object)*S
def solve(i):
 z={2:F('-.123652712552687'),4:F('-.0573070210666818')}.get(i,q**(i-1))
 iz=round(S*z)
 idx=np.arange(N)!=i
 W=T[idx,:][:,idx]-np.eye(N-1,dtype=object)*iz
 R=apply_triangle(W)
 L=apply_triangle(W,True)
 Z=R@((np.diag(W)[:,None]*L)//S)//S
 for k in range(8):
  Z=Z@((2*I)-(W@Z)//S)//S
 err=max(matnorm(W@Z-I*S),matnorm(Z@W-I*S))
 assert err*10**18<S**2,(i,err/S**2)
 v=np.insert(-(Z@T[idx,i])//S,i,S)
 u=np.insert(-(T[i,idx]@Z)//S,i,S)
 A=T-np.eye(N,dtype=object)*iz
 right=A@v
 left=u@A
 print(i,'def',err/S**2,'norm',matnorm(Z)*abs(iz)/S**2,'r',norm(right[idx])/S**2,max(abs(left[idx]))/S**2,'f',right[i]/S**2,'l0',u[0]/S,'read',read@v/S**2,'chi',chi[i]@v[:16]/S**2,flush=True)
 assert abs(iz)*10**6>S
 assert matnorm(Z)*abs(iz)<14*S**2
 assert norm(right[idx])*10**24<S**2 and max(abs(left[idx]))*10**24<S**2
 assert norm(v)<6*S and max(abs(u))<3*S
 assert (-1)**i*u[0]*10**5>7*S and read@v*10**5>19*S**2
 assert u@v>F('.88')*S**2
 assert norm(Z[:,0])*abs(iz)<14*abs(u[0])*S
 assert (chi[i]@v[:16])*10**5< -9*S**2
 assert max(abs(chi[i]))*S*10< -22*(chi[i]@v[:16])
 if i<6:
  assert abs(right[i])*10**14<S**2
 else:
  assert abs(right[i])<F('.0034')*abs(iz)*S
  assert u@v>F('.989')*S**2
  assert norm(Z@v[idx])*abs(iz)<8*S**3
  assert max(abs(u[idx]@Z))*abs(iz)<F('1.31')*S**3
  assert max(abs(read[idx]@Z))*abs(iz)<2*(read@v)*S
for i in range(2,16):solve(i)
print('PASS signed jet comparisons')

assert abs(y[0])-norm(y[1:])>S//2 and norm(x)<F('.61')*S
for i,bound in enumerate([2,2,1]):
 import math
 assert sum(abs(v)*math.perm(j,i)*F('.34')**(j-i) for j,v in enumerate(f) if j>=i)<bound
assert norm(mul(y,rho,16)[1:])+abs(y[0]*rho[0]-S*S)<10**4*S
print("PASS profile comparisons")
