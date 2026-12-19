# Lemma 6.6, case m = 6: D_7(c) has no zero with infinite orbit of 0.
# With b = u c^2 - c - 1, the polynomial g(u,c) = D_7(c) has, after each of the
# substitutions u = i(1+X), c = j(3+Y) (i, j = +-1), only nonzero coefficients
# of one sign; this excludes |c| >= 3.  The cases c = -2, 2 are settled by the
# integer roots of the remaining polynomials in u.
# Output: printed lines "x [list]" give each integer root b = x of the
# elimination polynomial and the integer c that are common zeros at that b.
from eliminate import *
from math import comb
def sub(f,a,b):
 h=P()
 for (i,j),v in f.items():h+=v*a**i*b**j
 return h
def orthant(f,A,C):
 return all(len(set(v>0 for v in sub(f,i*(r+A),j*(c+C)).values()))==1 for i in [-1,1] for j in [-1,1])
f=border(r,c,7)
g=sub(f,r*c*c-c-1,c)
print(low(g,3))
for A in [1,2,3,4,5,10]:
 for C in [2,3,4,5,6,7,8,10,15,20,30,50,100]:
  if orthant(g,A,C):
   print(A,C);break
assert low(sub(f,r*c-1,c),2)==(1+r)*c
for i in [-1,1]:
 for j in [-1,1]:
  h=sub(g,i*(r+1),j*(c+3))
  print(i,j,len(h),h[0,0],min(abs(v) for v in h.values()))
  assert all(v*h[0,0]>0 for v in h.values())
for x in [-2,2]:
 h=ev(P({(j,i):v for (i,j),v in g.items()}),x)
 print(x,h,roots(h))
