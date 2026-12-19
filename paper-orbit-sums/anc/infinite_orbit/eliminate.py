# Elimination of c from two polynomials f, g in Z[b,c].
# res(): Bezout matrix of f(X)g(Y)-g(X)f(Y) over (X-Y), determinant by
# fraction-free elimination.  interp(): this determinant is a polynomial in b of
# known degree bound; it is computed at b = 0, 1, ..., bound and interpolated
# exactly (Newton forward differences).  roots(): all integer roots of an
# integer polynomial (small roots removed first, then p-adic lifting until the
# modulus exceeds twice the constant term).  Run directly: the pair D_8(c), J_7.
from check import *
from math import factorial,gcd
def bareiss(a):
 d=s=1
 for i in range(len(a)-1):
  if not a[i][i]:
   k=next((j for j in range(i+1,len(a)) if a[j][i]),None)
   if k is None:return 0
   a[i],a[k]=a[k],a[i];s=-s
  v=a[i][i]
  for j in range(i+1,len(a)):
   w=a[j][i]
   for k in range(i+1,len(a)):
    a[j][k]=(a[j][k]*v-w*a[i][k])//d
  d=v
 return s*a[-1][-1]
def ev(h,x):
 a=[0]*(1+max(j for i,j in h))
 for (i,j),v in h.items():a[j]+=v*x**i
 return a
def res(f,g):
 # Bezout matrix for fixed maximum degree, padding smaller polynomial
 n=max(len(f),len(g))-1
 f=f+[0]*(n+1-len(f));g=g+[0]*(n+1-len(g))
 a=[[0]*n for _ in range(n)]
 for i in range(n+1):
  for j in range(i):
   v=f[i]*g[j]-f[j]*g[i]
   for k in range(i-j):a[i-1-k][j+k]+=v
 return bareiss(a)
def interp(f,g):
 n=max(j for i,j in f.keys()|g.keys())*(max(i for i,j in f)+max(i for i,j in g))
 t=[res(ev(f,x),ev(g,x)) for x in range(n+1)]
 a=[0]*(n+1);u=[1]
 for k in range(n+1):
  v,w=divmod(t[0],factorial(k));assert w==0
  for j,y in enumerate(u):a[j]+=v*y
  t=[y-x for x,y in zip(t,t[1:])]
  u=[x-k*y for x,y in zip([0]+u,u+[0])]
 while a and not a[-1]:a.pop()
 return a
def val(a,x):
 v=0
 for y in a[::-1]:v=v*x+y
 return v
def strip(a,x):
 while a and not val(a,x):
  for i in range(len(a)-1,0,-1):a[i-1]+=x*a[i]
  assert a[0]==0
  a=a[1:]
 return a
def roots(a):
 assert a
 out=[]
 for x in [0,1,-1,2,-2,3,-3,4,-4]:
  if not val(a,x):out.append(x);a=strip(a,x)
 d=gcd(*a);a=[v//d for v in a]
 print('remainder',len(a)-1,a[0],flush=True)
 if len(a)==1:return out
 for p in [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]:
  t=[x for x in range(p) if val(a,x)%p==0]
  if not t:return out
  if all(val(a,x+p)%(p*p)!=val(a,x)%(p*p) for x in t):
   for x in t:
    m=p
    while m<=2*abs(a[0]):
     x+=m*((-val(a,x)//m)*pow((val(a,x+p)-val(a,x))//p,-1,p)%p)
     m*=p
    if x>m//2:x-=m
    if not val(a,x):out.append(x)
   return out
 raise ValueError
if __name__=='__main__':
 f=border(r,c,8);g=pert(r,c,7)
 a=interp(f,g)
 for x in roots(a):
  h=ev(f,x)
  if not any(h):h=ev(g,x)
  print(x,[y for y in roots(h) if not val(ev(g,x),y) and not val(ev(f,x),y)])
