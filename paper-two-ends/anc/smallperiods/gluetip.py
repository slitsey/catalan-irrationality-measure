"""One-point overlap, nonvanishing and the phase of the inverse branch."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from refinetip import *
def test():
    ctx.prec=140;ctx.cap=681;settings()
    C,r,c,R=bt.C,bt.r,bt.c,bt.R
    X=unpack(read('base-tip.txt')[0],680)
    v,d,h,p,k,b,t,rho=X
    for f in [v,h,d,diff(k)]:
        print('margin',2*abs(f[0])-sm(f),'reciprocal',sm(1/f).str(6))
    y=bt.cpl('.50','-.20')
    l=(y-C)/r;m=(y-c)/R
    pp=1+(y-1)*ev(d,l);pm=ev(p,m)
    print('overlap arguments',abs(l),abs(m),'points',pp,pm,'distance',abs(pp-pm))
    z=(-pm-c)/R
    print('linearizer',abs(z),abs(ev(diff(k),z)),sm(diff(diff(k))))
    print('v at 1, U prime at beta',abs(ev(v,(1-C)/r)),abs(2*b*rho))
    print('K prime at a',abs(ev(diff(k),(bt.a0-c)/R)/R))
if __name__=='__main__':test()
