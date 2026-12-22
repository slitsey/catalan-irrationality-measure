"""Outward scalar calculations used in the passage from meshes to disks."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bounds import *
from math import comb
class Jet:
    def __init__(self,v=0,a=0,b=0):
        self.x=[B(t).upper() for t in [v,a,b]]
    def __add__(self,r):
        return Jet(*[x+y for x,y in zip(self.x,jet(r).x)])
    __radd__=__add__
    def __mul__(self,r):
        v,a,b=self.x;w,c,d=jet(r).x
        return Jet(v*w,a*w+v*c,b*w+2*a*c+v*d)
    __rmul__=__mul__
    def __pow__(self,n):
        if n==0:return Jet(1)
        if n==1:return self
        x=self**(n//2);return x*x*(self if n%2 else 1)
    def reciprocal(self,minimum):
        w=1/B(minimum);v,a,b=self.x
        return Jet(w,a*w*w,b*w*w+2*a*a*w**3)
    def grid(self,value):
        v,a,b=self.x
        return Jet(v.min(B(value)+b*5/2048**2),a,b)
def jet(x):return x if isinstance(x,Jet) else Jet(x)
def outer(m):
    data,r,b=load(m)
    def mass(p):
        return Jet(*(sum(abs(x)*B('1.08')**i*i**j for i,x in enumerate(p)) for j in range(3)))
    def poly(k):return [mass(x) for x in data[k[0]:k[1]]]
    def at(f,x):return sum(c*x**j for j,c in enumerate(f))
    o=[-sum(data[i][j]*2*i*alpha**(i-1)/R for i in range(1,40)) for j in range(256)]
    rho=mass(o).reciprocal(o[0]-mass([0]+o[1:]).x[0])
    g=poly((0,40));H=[Jet(1),Jet(S)]+poly((40,70))
    a=Jet(1,1,1)*r*B('1.08')*Jet(1+b,B('1.08')*b,B('1.08')*b).reciprocal(1-B('.08')*b)
    v=mass(data[70])+a*sum(poly((71,110)))
    t=a*mass(data[110])
    print('outer predictor totals',pretty([at(g,1).x[0],at(H,1).x[0],a.x[0],v.x[0],t.x[0],rho.x[0],sum(mass(x).x[0] for x in data[111:])]))
    limits=['.441','.775','.891','.893','.556','.775','.750','.609']
    u=[rho,rho**2*v*(1/S),rho*t*v*(1/S)]
    for i in range(3):u[i]=u[i].grid(limits[i])
    for i in [0,1,2,4]:
        w=at(g if i==4 else H,u[i])
        u.append(((w**2+C)*(1/R)).grid(limits[len(u)]))
    u.append(((a*a*(R+C)+C)*(1/R)).grid(limits[-1]))
    for x in u:print('outer arg',pretty(x.x))
    return u
def constants(m):
    data,r,b=load(m)
    def mass(row):return sum(map(abs,row))
    o=[-sum(data[i][j]*2*i*alpha**(i-1)/R for i in range(1,40)) for j in range(256)]
    g,h,wa,dd,d,k,j,y,e,eta=[[mass(row) for row in data[i:l]] for i,l in [(0,40),(40,70),(70,71),(71,110),(110,111),(111,151),(151,181),(181,221),(221,222),(222,223)]]
    def ns(f):
        return [sum(B(x)*i**0 for i,x in enumerate(f)),sum(B(x)*i for i,x in enumerate(f)),sum(B(x)*i*(i-1) for i,x in enumerate(f))]
    print('unit mass',pretty([mass(o)-4, r/(1+2*b),r,*ns(g),*ns([1,S]+h),wa[0],sum(dd),d[0],sum(k),sum(j),sum(y),e[0],eta[0]]))
    print('unit scalar margins',pretty([abs(data[i][0])-mass(data[i][1:]) for i in [110,221]]))
    print('outer norms',pretty([sum(sum(abs(v)*B('1.08')**j for j,v in enumerate(row))*i**l for i,row in enumerate(seq)) for seq in [data[:40],[[B(1)],[S]]+data[40:70]] for l in [0,1,2]]))
if __name__=='__main__':
    for m in [1,2]:
        outer(m);constants(m)
