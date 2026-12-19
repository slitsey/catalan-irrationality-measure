# Lemma 6.7, rows 4-5: common integer zeros (b, c) of E_n and J_n for n = 5, 6.  E_n is J_n with
# its last row replaced by evaluation at z_2 = c(b+c+1).
# Output: printed lines "x [list]" give each integer root b = x of the
# elimination polynomial and the integer c that are common zeros at that b.
from eliminate import *
def nextpole(n):
 a=moments(r,c,2*n)
 return det([[a[i+j]+r*c**(i+j) for j in range(n)] for i in range(n-1)]+[[(c*(r+c+1))**j for j in range(n)]])
def checkpair(f,g):
 a=interp(f,g)
 print('degree',len(a)-1,flush=True)
 for x in roots(a):
  h=ev(f,x)
  if not any(h):h=ev(g,x)
  print(x,[y for y in roots(h) if not val(ev(g,x),y) and not val(ev(f,x),y)],flush=True)
for n in [5,6]:
 print('parent',n,flush=True)
 checkpair(nextpole(n),pert(r,c,n))
