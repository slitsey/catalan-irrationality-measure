# Symbolic checks over Z[b,c] used in Section 6.2 (infinite orbit of 0), Lemma 6.6.
# Polynomials in (b, c) are dicts {(i, j): coeff} for b^i c^j; r stands for b.
# moments(b,c,N) gives c_1..c_N of G_T from G(x) = 1/x + G(T(x)).
# border(b,t,n) = D_n(t): n-1 Hankel rows and a last row of evaluation at t.
# pert(b,c,n) = J_n = det(c_{i+j+1} + b c^{i+j}).  calc(b,c) = -D_5(c).
# The script checks every identity, congruence and special value used for the
# convergents of degrees four, five and six (Lemma 6.6), and for the
# determinants J_3 and J_4, and prints PASS.
class P(dict):
 def __add__(a,b):
  b=pol(b); d=P(a)
  for i,v in b.items():d[i]=d.get(i,0)+v
  return P((i,v) for i,v in d.items() if v)
 __radd__=__add__
 def __neg__(a):return P((i,-v) for i,v in a.items())
 def __sub__(a,b):return a+-b
 def __rsub__(a,b):return -a+b
 def __mul__(a,b):
  d=P()
  for (i,j),v in a.items():
   for (k,l),w in pol(b).items():d[i+k,j+l]=d.get((i+k,j+l),0)+v*w
  return d+0
 __rmul__=__mul__
 def __pow__(a,n):return a*a**(n-1) if n else pol(1)
def pol(x):return x if isinstance(x,P) else P({(0,0):x})
r=P({(1,0):1});c=P({(0,1):1})
def calc(b,c):
 t=c*(b+c+1)
 A=lambda x:(b+1)*x*x+(b*b+b+1-c)*x+c-1
 C=b*(c-1)**2-(b+1)**2
 return C*A(t)+(b+c)*A(c)*(b+1-(t-1)*(c-1))
def J(b,c):
 s=[1,1,-b,b*b-c+1,-b**3+2*b*c-2*b]
 a,d,e,f,g=[v+b*c**i for i,v in enumerate(s)]
 return a*(e*g-f*f)-d*(d*g-f*e)+e*(d*f-e*e)
def det(M):
 d={0:pol(1)}
 for row in M:
  h={}
  for mask,x in d.items():
   for i,v in enumerate(row):
    if mask>>i&1: continue
    z=mask|(1<<i)
    y=x*v
    h[z]=h.get(z,0)+(-y if (mask>>(i+1)).bit_count()%2 else y)
  d=h
 return d[(1<<len(M))-1]
def moments(b,c,N):
 out=[pol(0)]*(N+1)
 for i in range(1,N+1):
  out[i]=pol(int(i==1))
  for j in range(1,i//2+1):
   for k in range((i-2*j)//2+1):
    from math import comb
    h=i-2*j-2*k
    out[i]+=out[j]*(-1)**(k+h)*comb(j+k+h-1,k+h)*comb(k+h,k)*b**h*c**k
 return out[1:]
def border(b,c,n):
 a=moments(b,c,2*n)
 return det([a[i:i+n] for i in range(n-1)]+[[c**j for j in range(n)]])
assert border(r,c,5)==-calc(r,c)
print('D6',border(r,pol(1),6),border(r,pol(0),6))
print(calc(5,-2),J(-64,9),J(-100,-9))
def pert(b,c,n):
 a=moments(b,c,2*n)
 return det([[a[i+j]+b*c**(i+j) for j in range(n)] for i in range(n)])
assert pert(r,c,3)==J(r,c)
assert calc(r,pol(1))==-(r+1)**4*(2*r+3)
def low(h,n):return P((k,v) for k,v in h.items() if k[1]<n)
assert low(calc(r,c),1)==r+1
assert low(calc((r-1)*c-1,c),2)==r*c
h=calc(r*c*c-c-1,c)
assert low(h,3)==(1+r)*c*c
assert calc(-c-1,c)==c*c*(1+c-c*c)
for u,z in [(-1,5),(c*c-c-1,4)]:
 h=calc(u*c*c-c-1,c)
 assert low(h,4)==z*c**3
 for n in range(2,z+1):
  if z%n==0:
   for x in [n,-n]:assert sum(v*x**j for (i,j),v in h.items())
assert calc(5,-2) and calc(-19,-2)
assert low(J(r,c),1)==-1-r
assert low(J(r*c-1,c),2)==(2-r)*c
assert J(r,pol(1))==-r*(r+1)**3
assert low(J(-(c-1)**2,c),3)==-9*c*c
for x in [-9,-3,3,9]:
 assert bool(J(-(x-1)**2,x))==(x!=3)
for x in [-3,-2,2,3]:
 for b in range(-(x-1)**2,(x-1)**2+1):
  if b and (x-1)**2%b==0 and (b+1-2*x)%(x*x)==0:
   assert bool(J(b,x))==((b,x)!=(-4,3))
assert border(r,pol(0),6)==pol(1)
assert border(r,pol(1),6)==2*(r+1)**5*(r+2)
assert border(r,pol(1),7)==2*(r+1)**6*(r+2)
assert border(r,pol(0),7)==r+1
assert pert(r,pol(0),6)==-1-r-r*r
assert pert(pol(0),c,4)==pol(1)
assert low(pert(pol(-1),c,4),3)==c*c
assert low(pert(pol(1),c,4),1)==pol(8)
for x in [1,2,-2,4,-4,8,-8]:assert pert(pol(1),pol(x),4)
print('PASS')
