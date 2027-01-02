"""Select interpolation windows for the necessary finite clock equations."""
import math,sys
def data(b,N,l,r,wn=.65):
    A=2*b
    def v(i):return -math.expm1(-A*i)/A if A else i
    R=-v(-wn)
    V=[v(i) for i in range(-l,r+1)]
    D=[min(v(i)-v(-N-1), (math.exp(A*(N+.5))+math.exp(-A*i))/A if A else math.inf) for i in range(-l,r+1)]
    rem=math.exp(A)*(1+1/D[l])/(1-R/D[l])*R
    for j,y in enumerate(V):
        if j!=l:rem*=(abs(y)+R)/D[j]
    cost=0
    for j,y in enumerate(V):
        p=1.
        for k,w in enumerate(V):
            if j!=k:p*=(abs(w)+R)/abs(w-y)
        cost+=p
    return rem,cost
if __name__=='__main__' and len(sys.argv)==1:
    for b in [0,.002,.005,.01,.02,.03,.04,.05,.075,.10,.125,.15,.20,.25,.275]:
        best=None
        for N in range(9,150,2):
            if 2*b*N>16:break
            for k in range(3,min(N,34)+1):
                A=2*b
                if (k*2+1)*math.log10(N/k*3)+(k*2+1)*(A*N/2)*.45<26:continue
                for l,r in [(k,k),(min(2*k,N),k),(min(k*3//2,N),k//2)]:
                    rem,cost=data(b,N,l,r)
                    if rem<1e-27 and cost<1e3:
                        v=(N+l+r+5*math.log10(cost)+1.8*A*N,N,l,r,rem,cost)
                        if best is None or v<best:best=v
        print(b,best,flush=True)


# All operations below use Arb upper bounds, with exp averages over real intervals.
def enclose(makeplan,debug=False):
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    import pencil as pc
    a=pc.a;pc.ctx.prec=128
    for lo,hi,N,l,r in makeplan:
        assert max(l,r)<=N and min(l,r)>=1
        ev=ew=eg=a(0)
        for k in range(lo,hi):
            A=a(k)/500;B=a(k+1)/500
            def v(t,x):return (-t*x).expm1()/(-t) if not t.is_zero() else a(x)
            jrange=range(-l,r+1)
            R=-v(B,-a('.82'))
            Y={i: R+(v(A,i) if i>0 else -v(B,i)) for i in jrange}
            D={i:v(A,i)-v(A,-a(N)-a('.5')) for i in jrange}
            rem=B.exp()*(1+1/D[0])*R/(1-R/D[0])
            for i in jrange:
                if i:rem*=Y[i]/D[i]
            total=a(0)
            for i in jrange:
                t=a(1)
                for j in jrange:
                    if j==i:continue
                    u,h=sorted((i,j))
                    step= (v(A,min(h,0))-v(A,min(u,0)))+(v(B,max(h,0))-v(B,max(u,0)))
                    t*=Y[j]/step
                total+=t
            pc.require(R>0 and D[0]>R,'radius')
            pc.require(rem>0 and total>0,'positive')
            ev=ev.max(rem);ew=ew.max(total);eg=eg.max(B*N)
        if debug:print(lo,hi,N,l,r,'bounds',float(ev),float(ew),float(eg))
        else:
            pc.require(ev<a('1.25e-29') and ew<541 and eg<10,'window')
grid=[(0,6,59,17,17),(6,15,53,17,14),(15,30,46,17,11),(30,55,39,16,8),(55,85,30,14,7),(85,130,27,14,5),(130,180,23,13,4),(180,225,20,12,4),(225,275,18,10,3)]
if __name__=='__main__' and len(sys.argv)>1:
    assert grid[0][0]==0 and grid[-1][1]==275
    assert all(i[1]==j[0] for i,j in zip(grid,grid[1:]))
    enclose(grid,sys.argv[1]=='debug')
    if sys.argv[1]=='check':print('WINDOW PASS, 275 closed boxes, 9 windows, relative remainder <1.25e-29, norm <541')






