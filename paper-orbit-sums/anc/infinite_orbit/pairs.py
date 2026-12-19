# Lemma 6.7, rows 1-3: common integer zeros (b, c) of D_{n+1}(c) and J_n, n = 7, 8, 9.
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
for n in [7,8,9]:
 print('unit',n,flush=True)
 checkpair(border(r,c,n+1),pert(r,c,n))
