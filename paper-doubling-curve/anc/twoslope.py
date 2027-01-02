"""Exact fixed-point inequalities for the logarithmic tangent proof.

All real variables use units 1/J. Products and quotients round outwards
using integer arithmetic. No profile or finite order is approximated.
"""
from functools import lru_cache
from sys import argv
J = 10**10
assert __debug__
assert J in (10**10,10**11,10**12)
def dn(x,y): return x*y//J
def up(x,y): return -((-x*y)//J)
def div(x,y):
    assert y>0
    return x*J//y
def ceil(x,y):
    assert y>0
    return -((-x*J)//y)
def dec(n): return n*(J//1000)
def fmt(x): return f'{x/J:.8f}'  # display only

@lru_cache(50000)
def expbox(x):
    assert 0<=x<=4*J
    a=b=J
    for i in range(34,0,-1):
        a=J+x*a//(J*i)
        b=J-((-x*b)//(J*i))
    return a,b+1  # e^4 4^35/35! < 1/J

@lru_cache(50000)
def logbox(x):
    assert x>0
    if x<J:
        return -logbox(ceil(J,x))[1],-logbox(div(J,x))[0]
    # Reduce by powers of 2.  Twice atanh((x-1)/(x+1)).
    if x>2*J:
        return logbox(2*J)[0]+logbox(x//2)[0],logbox(2*J)[1]+logbox((x+1)//2)[1]
    a=div(x-J,x+J); b=ceil(x-J,x+J)
    L=dn(a,a); H=up(b,b)
    low=high=0
    for i in range(23,0,-2):
        low=J//i+dn(low,L)
        high=(J+i-1)//i+up(high,H)
    return 2*dn(a,low),2*up(b,high)+1

@lru_cache(50000)
def hyper(b):
    # tanh(b/2)/(b/2), ((b/2)/sinh(b/2))^2, sech^2(b/2), reversed tanh
    if b==0:return J,J,J,J,J,J,0,0
    lo,hi=expbox(b)
    a=div(lo-J,lo+J); A=ceil(hi-J,hi+J)
    return (div(2*a,b),min(J,ceil(2*A,b)),
            dn(lo,dn(div(b,hi-J),div(b,hi-J))),min(J,up(hi,up(ceil(b,lo-J),ceil(b,lo-J)))),
            J-up(A,A),J-dn(a,a),A,a)

# Necessary data only. A failed verification is subdivided by search.
def bounds(box):
    # Pairs t,T = step, m,M and v,V = symmetric Pick mean and variance,
    # k,K = first compressed mean.  Other letters are local to the code.
    t,T,m,M,v,V,k,K,nu,eps=box
    l=div(J,expbox((T+1)//2)[1]); q=ceil(J,expbox(t//2)[0])
    e=up(T,eps)
    ee=up(e,e)
    emin=dn(t,nu)
    ee0=dn(emin,emin)
    U=J+(ee+11)//12
    if m>U or v>up(M,U-m) or up(K,M)<v or k>U or up(U-k,U-m)<v:return
    K=min(K,U)
    m0=m; M0=M
    v0=v
    V0=V
    def jet(x,X):
        # Lower and upper bounds for x/A(x), A'(x)(x/A(x))^2, -N_A/2, (S_A+E0^2/2)/6.
        # The actual x never exceeds 1.
        X=min(X,J)
        assert 0<=x<=X
        b0=dn(emin,x); b1=up(e,X)
        r0,q0,p0,a0=hyper(b1)[::2]
        r1,q1,p1,a1=hyper(b0)[1::2]
        X1=up(X,r1)
        x=dn(x,r0)
        L=div(J,J+up(K,X1)); Z=ceil(J,J+dn(U,x))
        c0=div(k,U)
        def hi(a):return J-dn(c0,J-a)
        a=L; b=hi(Z); c=dn(L,L); d=hi(up(Z,Z))
        f=dn(c,L); g=hi(up(up(Z,Z),Z))
        i=dn(c,c); j=hi(up(up(Z,Z),up(Z,Z)))
        lo=dn(v,dn(x,x)); high=up(V,up(X1,X1))
        dl=max(J,J+dn(m,x)-up(high,b))
        dh=J+up(M,X1)-dn(lo,a)
        pl=J+dn(lo,c); ph=J+up(high,d)
        nl=max(0,div(m-up(up(V,X1),b+d),dh)-ceil(up(up(V,X1),g),pl))
        nh=ceil(M-dn(dn(v,x),a+c),dl)-div(dn(dn(v,x),f),ph)
        if nh<0:nh=0
        sl=div(dn(v,i),up(ph,ph))
        sh=ceil(up(V,j+up(high,up(d,j)-dn(f,f))),dn(pl,pl))
        sh=min(sh,V) # Pick Schwarzian decreases
        return (div(dl,r1),ceil(dh,r0),dn(pl,q0),up(ph,q1),
                dn(nl,p0)+dn(emin,a1)//2,up(nh,p1)+(up(e,a0)+1)//2,
                dn(sl,dn(p0,p0)),up(sh,up(p1,p1)))
    d,D,p,P,n,N,s,S=jet(J,J)
    h=div(p,up(T,D)); H=ceil(P,dn(t,d))
    t2=(dn(t,t)-ee)//12; T2=(up(T,T)-ee0+11)//12
    l2=dn(l,l); q2=up(q,q); h2=dn(h,h); H2=up(H,H)
    if s+dn(t2+v0,l2)+dn(t2,h2)>V0:return
    if S+up(T2+V0,q2)+up(T2+V,H2)<v0:return
    y,Y=dec(140) if order<4 else dec(320),J
    for _ in range(5):
        a,A,b,B,*_=jet(div(y,T),ceil(Y,t))
        y=max(y,div(dn(div(J,expbox((e+1)//2)[1]),b),A));Y=min(Y,ceil(up(B,ceil(J,expbox(emin//2)[0])),a))
        if y>Y:return
    u=div(dn(y,expbox(y)[0]),A); w=ceil(up(Y,expbox(Y)[1]),a)
    z=max(y,t//2+logbox(div(dn(u,d),T))[0])
    Z=min(dec(3750),(T+1)//2+logbox(ceil(up(w,D),t))[1])
    if z>Z or z>T//2:return
    for _ in range(4):
        a,A,b,B,r,R,f,F=jet(div(z,T),ceil(Z,t))
        # D=q^-1 h Qz/Dz and M=D/Dz=q T exp(D)/D1
        u=max(u,div(z,A),div(dn(dn(l,t),expbox(z)[0]),D))
        w=min(w,ceil(Z,a),ceil(up(up(q,T),expbox(Z)[1]),d))
        if u>w:return
        h=max(h,div(dn(dn(l,z),a),B))
        H=min(H,ceil(up(up(q,Z),A),b))
        if h>H:return
        # 2m_1=2m_0(1-q)+Tq-h(T-2m_z).
        n=max(n,dn(m0,J-(q if m0>=0 else l))+dn(t,l)//2-up(H if T>=2*r else h,T-2*r)//2-1)
        N=min(N,up(M0,J-l)+(up(T,q)+1)//2-(dn(h if t>=2*R else H,t-2*R)//2))
        if n>N:return
        # solve nonlinearity identity for m
        m0=max(m0,div(n-(up(T,q)+1)//2+dn(h,t-2*R)//2,J-l)) if t>=2*R else m0
        M0=min(M0,ceil(N-dn(t,l)//2+(up(H,T-2*r)+1)//2,J-q)) if T>=2*r else M0
        if m0>M0:return
        if s+dn(t2+v0,l2)+dn(t2+f,h2)>V0 or S+up(T2+V0,q2)+up(T2+F,H2)<v0:return
        z=max(z,dn(u,a),div(dn(h,b),up(q,A)))
        Z=min(Z,up(w,A),ceil(up(H,B),dn(l,a)))
        if z>Z or z>T//2:return
    # M=tau exp(tau)/Dtheta. Invert by a mean value bound.
    for _ in range(2):
        a,A,*_=jet(div(y,T),ceil(Y,t))
        center=(y+Y)//2
        el,eh=expbox(center)
        dl=dn(J+y,expbox(y)[0])
        dh=up(J+Y,expbox(Y)[1])
        low=dn(u,a)-up(center,eh)
        high=up(w,A)-dn(center,el)
        y=max(y,center+div(low,dh if low>=0 else dl))
        Y=min(Y,center+ceil(high,dl if high>=0 else dh))
        if y>Y:return
    # Upper bound for the physical nonlinearity at tau.
    mid=ceil(2*jet(div(y,T),ceil(Y,t))[5],t)
    # S_1 also bounded by step identity.
    S=min(S,V0-dn(t2+v0,l2)-dn(t2+f,h2))-ee0//12
    a,A,b,B,*_=jet(div(y,T),ceil(Y,t))
    eps=min(eps,ceil(-2*logbox(div(dn(y,a),B))[0],t))
    if eps<nu:return
    return t,T,m0,M0,v0,V0,y,Y,z,Z,n,N,h,H,r,R,S,mid,l,q,U,eps,nu


# Joint Green-column bound (5). No sign choice on the two sides of a jump.
def verify(row):
    t,T,m,M,v,V,y,Y,z,Z,n,N,h,H,r,R,S,mid,l,q,U,eps,nu=row
    if not (t>=dec(Tlo) and T<=dec(Thi) and m>=dec(320) and M<=dec(610)
            and v>=dec(30) and V<=dec(varmax) and y>=dec(taulo) and Y<=dec(tauhi)
            and z>=dec(Dlo) and Z<=dec(2730) and h>=dec(100) and H<=dec(hhi)
            and n>=dec(185) and N<=dec(620) and r>=dec(300) and R<=dec(620)
            and Z-y<=dec(span)):return
    # gamma bounds on [0,D], and on [tau,D]
    loss=0 if 2*r>=up(T,eps) else (up(up(eps,eps),Z)+1)//2
    if div(2*r,T)-loss<dec(gmin) or ceil(2*M,t)+loss>dec(gmax):return
    if mid+(0 if not loss else (up(up(eps,eps),Z-y)+1)//2)>dec(gleft):return
    # positive Schwarzian and logarithmic derivative budget
    plus=ceil(6*V,dn(t,t))
    if major and plus>smax*J//10000:return
    if up(ceil(4*U+up(up(T,eps),up(T,eps)),t),ceil(plus,J-up(eps,eps)+2*plus))>dec(pert):return
    I=div(2*dn(m,J-q),up(T,q)); O=ceil(2*up(M,J-l),dn(t,l))
    F=div(2*n,up(T,H)); G=ceil(2*N,dn(t,h))
    if G>3*J or O>5*J:return
    L=dn(z-Y,z-Y)//2; W=(up(Z-y,Z-y)+1)//2
    i=dn(y,y)//2; o=(up(Y,Y)+1)//2
    # Matrix for V''(tau), kappa.
    a1=dn(t,t//2-Y)+div(i,q)-ceil(W,h)
    A1=up(T,(T+1)//2-y)+ceil(o,l)-div(L,H)
    if MODE=='unit':
        b1=div(J,H)-2*J+dn(-T+div(y,q)+div(z-Y,H),nu)
        B1=ceil(J,h)-2*J+up(eps,-t+ceil(Y,l)+ceil(Z-y,h))
    else:
        b1=div(J,H)-2*J
        B1=ceil(J,h)-2*J
    c=t+z-2*Y+dn(I,i)-up(J+G,W)
    C=T+Z-2*y+up(O,o)-dn(J+F,L)
    if MODE=='unit' and -T+div(y,q)+div(z-Y,H)<0:return
    ef=-2*J+dn(I,y)+dn(J+F,z-Y)
    eg=-2*J+up(O,Y)+up(J+G,Z-y)
    if MODE=='unit':
        F+=dn(ef,eps) if ef<0 else dn(ef,nu)
        G+=up(eg,eps) if eg>=0 else up(eg,nu)
    det=dn(b1,c)-up(A1,G)
    if min(a1,b1,c,F,det)<=0:return
    r0=div(J,q)-J; R0=ceil(J,l)-J
    top=up(B1,C)-dn(a1,F)
    def resp(x,X,j,J1):
        low=dn(F,x)-up(B1,J1)
        high=up(G,X)-dn(b1,j)
        return (div(low,det if low<0 else top),ceil(high,det if high>0 else top),
                ceil(max(0,up(C,X)-dn(a1,j),up(A1,J1)-dn(c,x)),det))
    P,Q,K=resp(dn(r0,i),up(R0,o),dn(I,i),up(O,o))
    # Each control is (lower C, upper C, upper |kappa|) for C=V'' below sigma.
    start=(-Q-J,-P-J,K)
    mid=resp(dn(t-Y,t-Z)//2,(up(T-y,T-z)+1)//2,t-Y,T-y)
    edge=resp(dn(t-Z,t-Z)//2,(up(T-z,T-z)+1)//2,t-Z,T-z)
    last=resp(0,0,(t-Z)//2,(T-z+1)//2)
    def half(A,B):
        return tuple((x+y+int(i>0))//2 for i,(x,y) in enumerate(zip(A,B)))
    def split(A,B,C):
        return [A,half(A,B),half(half(A,B),half(B,C)),half(B,C),C]
    costs=[]
    def add(row,zone):
        p,q,k=row
        before=max(-p,q)
        after=max(-p-J,q+J)
        both=max(before,after)
        costs.append((before if zone else both,after if zone==0 else both if zone==1 else before,
                      k,l0 if zone==0 else H if zone==1 else 0,before,after,zone))
    l0=q
    for row in [(-J,-J,0),start]:add(row,0)
    for row in split(start,mid,edge):add(row,1)
    for row in split(edge,last,(0,0,0)):add(row,2)
    left=2*(ceil(up(up(2*M,J-l),Y),t)-2*l)
    right=2*(up(ceil(2*N,t)+H,Z-y)-2*h)
    num=6*S-2*dn(n,n)
    costK=ceil(2*(M-n)+ceil(num,dn(t,h) if num>=0 else up(T,H)),t)

    def arm(L,p,dist,negN,weight,linear):
        # total mass of S+ via Cauchy on N+nu tanh
        z=div(p,dist)
        drop=div(dn(max(0,z-eps),max(0,z-eps)),2*z)
        return up(weight,L+up(up(dec(2137),eps),dist)),(up(up(2*linear,eps),negN-drop) if MODE=='unit' else 0)
    ll,kl=arm(left,l,Y,ceil(up(2*M,J-l),t),dec(lw),dec(lk))
    rr,kr=arm(right,h,Z-y,ceil(2*N,t)+H,dec(rw),dec(rk))
    # w(1)=a, with Pick poles u<=1/a.  Lower bound on a m_a.
    e=up(T,eps)
    low,_,_,_,_,P,th,_=hyper(e)
    # m_a >= n - e tanh(e/2)/2
    r=dn(low,max(0,n-(up(e,th)+1)//2))
    # bound positive integral of L_nu R
    excess=0
    for ix in range(12):
        x=J*ix//12; X=(J*(ix+1)+11)//12
        b=up(up(X,J+up(M,X)),4*(ceil(J,J+x)-r))-2*J
        excess+=max(0,b)
    extra=ceil(up(V,excess),t)
    if MODE=='unit':
        kc=costK+extra+kl+kr+up(up(eps,eps),ceil(J,h)+up(T,eps))
    else:
        kc=costK+extra+up(up(eps,eps),ceil(J,h))+2*up(eps,eps)   # drift 2 nu^2 |kappa|, no slope charge
    ll=max(0,ll);rr=max(0,rr);kc=max(0,kc)
    cost=0
    for a,b,k,lead,bef,aft,zone in costs:
        W=max(bef,aft)
        # Integral of the absolute derivative from the center.
        field=up(a,o)+up(aft if zone!=2 else W,(up(T-y,T-y)+1)//2)
        if zone==1:field+=up(max(0,bef-aft),up(Z-y,T-y))
        cost=max(cost,lead+up(a,ll)+up(b,rr)+up(k,kc)+up(up(eps,eps),field))
    return cost,max(max(row[4:6]) for row in costs),max(row[2] for row in costs),det

def search():
    todo=[(dec(2197),dec(7476),0,dec(support),0,dec(var0),0,dec(support),J//end if end else 0,(J+order-1)//order)]
    tol=[dec(23),dec(5),dec(7),dec(95),dec(3)]
    total=success=0
    worst=[0,0,0,100*J]
    while todo:
        box=todo.pop()
        total+=1

        row=bounds(box)
        if not row:continue
        global MODE
        assert order!=2
        MODE='unit'; iu=verify(row)
        MODE='lam'; il=verify(row)
        MODE='both'
        info=None
        if iu and il and iu[0]<dec(9999)//10 and il[0]<dec(9999)//10:
            info=[max(iu[i],il[i]) for i in range(3)]+[min(iu[3],il[3])]
            WORST[0]=max(WORST[0],iu[0]); WORST[1]=max(WORST[1],il[0])
        if info and info[0]<dec(9999)//10:
            success+=1
            worst=[max(worst[i],info[i]) for i in range(3)]+[min(worst[3],info[3])]
            continue
        ix=max(range(5 if order<8 else 4),key=lambda i: (box[2*i+1]-box[2*i])*J//tol[i])
        j=2*ix
        if box[j+1]-box[j]<tol[ix]//8:
            print('Unresolved',list(map(fmt,box)),list(map(fmt,row)),info)
            raise SystemExit(1)
        center=(box[j]+box[j+1])//2
        todo.extend([box[:j]+(center,)+box[j+1:],box[:j+1]+(center,)+box[j+2:]])
    assert success
    print('band',order,end or "infinity",'boxes visited',total,'accepted',success)
    print('cost, left and right curvature weights, determinant lower bound' if order==2 else 'upper bounds on cost, alpha, kappa norm and lower determinant bound')
    print(" ".join(map(fmt,worst)), "raw cost",worst[0],flush=True)
    return total,success

def paired():
    # H on positive x. k(x) negative, abs bounded by lambda(1-exp(-x)).
    lam=ceil(J,expbox(dec(Tlo)//(2*end))[0])
    g=dec(gmin)
    bound=J
    for i in range(span):
        e=expbox(dec(i))[0]
        E=expbox(dec(i+1))[1]
        r=up(lam,J-div(J,E))
        u=dn(dec(lammin),J-ceil(J,e))
        H=ceil(ceil(lam,e),J+dn(g,u))
        low=div(div(dec(lammin),E),J+up(dec(gmax),r))
        k=up(r,J-dn(g,r)//2+(up(up(g,r),up(g,r))+2)//3)
        b=expbox(k)[1]
        h=ceil(up(lam,b),J-up(dec(gleft),b-J))
        f=min(up(lam,lam),up(H,h))
        bound=max(bound,ceil(J-dn(J-dec(gmax),low)-dn(g,f),J-f))
    bound=max(bound,J+up(dec(gmax),lam))
    b=expbox(dec(tauhi))[1]
    H=ceil(up(lam,b),J-up(up(dec(gleft),lam),b-J))
    a=dec(tauhi)
    left=up(a,up(H,bound-g)-J+up(H,dec(pert)))
    neg=up(a,J+up(H,dec(gleft+pert)))
    right=up(dec(span),bound+dec(pert))
    assert H<3*J and J-dn(J-dec(gmax),lam)>=g
    print("pair",*[fmt(v) for v in [bound,H,left,neg,right]],flush=True)
    def factors(neg,pos):
        return max(J+(neg+1)//2,(pos+1)//2-J+ceil(J,pos) if pos>J else J),max(J+neg,pos-J)
    return (*factors(neg,left),*factors(up(dec(span),dec(pert)),right))

def distortion():
    # x is the signed distance from tau. Distances within each cell
    # are bounded by monotonicity, including at the removable value x=0.
    c=dec(420); C=dec(major); z=dec(shape)
    least=J
    for i in range(-tauhi,span):
        left=i<0
        a=dec(-i-1 if left else i); b=a+dec(1)
        def endpoints(x):
            if x==0:return J,J
            l,h=expbox(x)
            if left:return div(l-J,x),ceil(h-J,x)
            return div(J-ceil(J,l),x),ceil(J-div(J,h),x)
        low,high=endpoints(a if left else b)[0],endpoints(b if left else a)[1]
        # u=(1-exp(-x))/x.  Lower bound for (lambda-H)/x.
        lam=dec(lammin); g=dec(gmin)
        base=J-dn(dn(lam,g),dn(a,low)) if left else J+up(g,up(b,high))
        gap=div(dn(dn(lam,J+dn(lam,g)),low),base)
        # An upper bound on |K/x| using the integrated extremal slope.
        # log(1+v)/v <= 1-v/2+v^2/3 for positive v.
        # -log(1-v)/v <= 1+v/2+v^2/3+v^3/(4(1-v)).
        if left:
            v=up(dec(145),up(b,high))
            L=up(high,J+(v+1)//2+(up(v,v)+2)//3+ceil(up(up(v,v),v),4*(J-v)))
            maxh=ceil(expbox(b)[1],J-v)
        else:
            v=dn(g,dn(a,low))
            L=up(high,J-v//2+(up(v,v)+2)//3)
            maxh=J
        assert maxh<=dec(3400)
        den=J+dn(z,dn(a,L)) if left else J-up(z,up(b,L))
        B=ceil(up(c,L),den)
        coef=dn((C//2-J),dec(855))//2+(-up(b,B) if left else dn(a,B))
        # (C/2-1)(1-.145)/2
        if coef<0:
            assert left
            gap=ceil(up(J+dec(145),high),J-v)
        loss=up(C,ceil(J,12*J)+ceil(up(smax*J//10000,up(maxh,maxh)),6*J))
        margin=dn(coef,gap)-B+div(c,J+(-dn(z,a) if left else up(z,b)))-loss
        least=min(least,margin)
        assert margin>0,(i,fmt(margin))
    print('distortion lower margin',fmt(least))


# Row units and meanings are specified in Section D.10 of the paper (band constants).
bands=[
(100, 0, 960, 6400, 6870, 96, 890, 945, 2400, 120, 1790, 1850, 4310, 1270, 3020, 1001, 251, 4000, 510, 84, 142),
(80, 100, 954, 6300, 6600, 106, 870, 945, 2300, 125, 1790, 1930, 4460, 1320, 3130, 1001, 251, 4100, 510, 83, 161),
(70, 80, 947, 6250, 6550, 106, 870, 945, 2300, 125, 1790, 1930, 4460, 1320, 3130, 1001, 251, 4100, 510, 83, 164),
(60, 70, 939, 6190, 6520, 106, 870, 928, 2300, 125, 1670, 1980, 4560, 1370, 3230, 1002, 251, 4200, 520, 83, 167),
(50, 60, 927, 6090, 6490, 106, 850, 923, 2230, 125, 1590, 2050, 4700, 1410, 3330, 1002, 251, 4300, 520, 83, 172),
(40, 50, 910, 5960, 6420, 106, 840, 915, 2150, 129, 1550, 2170, 4910, 1510, 3530, 1003, 252, 4500, 510, 82, 183),
(35, 40, 882, 5780, 6340, 116, 815, 902, 2040, 134, 1460, 2350, 5350, 1660, 3850, 1006, 253, 4800, 490, 81, 209),
(30, 35, 882, 5780, 6250, 116, 815, 902, 2040, 134, 1460, 2350, 5350, 1660, 3850, 1006, 253, 4800, 490, 81, 209),
(25, 30, 861, 5600, 6220, 125, 790, 890, 1940, 140, 1400, 0, 0, 0, 0, 1008, 254, 0, 0, 78, 240),
(20, 25, 829, 5470, 6120, 130, 750, 880, 1830, 145, 1360, 0, 0, 0, 0, 1012, 257, 0, 0, 76, 265),
(18, 20, 812, 5300, 6060, 136, 730, 875, 1770, 150, 1320, 0, 0, 0, 0, 1015, 258, 0, 0, 72, 300),
(16, 18, 791, 5200, 6000, 140, 710, 870, 1700, 157, 1300, 0, 0, 0, 0, 1019, 260, 0, 0, 70, 320),
(14, 16, 765, 5100, 5840, 140, 695, 855, 1600, 160, 1250, 0, 0, 0, 0, 1024, 263, 0, 0, 65, 330),
(12, 14, 732, 5020, 5780, 140, 680, 840, 1540, 162, 1200, 0, 0, 0, 0, 1033, 267, 0, 0, 61, 340),
(11, 12, 711, 4900, 5550, 135, 660, 820, 1490, 162, 1150, 0, 0, 0, 0, 1039, 271, 0, 0, 55, 350),
(10, 11, 688, 4800, 5500, 135, 650, 815, 1410, 165, 1110, 0, 0, 0, 0, 1047, 275, 0, 0, 55, 360),
(9, 10, 660, 4700, 5410, 135, 620, 810, 1350, 170, 1050, 0, 0, 0, 0, 1058, 280, 0, 0, 55, 370),
(8, 9, 626, 4550, 5320, 135, 600, 790, 1290, 175, 1000, 0, 0, 0, 0, 1073, 288, 0, 0, 55, 400),
(7, 8, 586, 4440, 5200, 132, 590, 770, 1210, 175, 970, 0, 0, 0, 0, 1096, 301, 0, 0, 60, 400),
(6, 7, 536, 4280, 5060, 130, 560, 750, 1110, 178, 900, 0, 0, 0, 0, 1130, 320, 0, 0, 60, 400),
(5, 6, 473, 4130, 4900, 125, 520, 720, 1000, 180, 840, 0, 0, 0, 0, 1187, 353, 0, 0, 60, 400),
(4, 5, 392, 3900, 4730, 120, 480, 700, 880, 180, 740, 0, 0, 0, 0, 1292, 418, 0, 0, 60, 400)]
# Short-order Green function. Use L_nu V as density.
def short(row):
    t,T,m,M,v,V,y,Y,z,Z,n,N,h,H,r,R,S,mid,l,q,U,eps,nu=row
    if z<=Y or t<=Z or h<=0:return
    lam=ceil(J,expbox(dn(t,nu)//2)[0])
    slope=ceil(H,l)
    if up(eps,slope)>=J or lam>=J:return
    g=ceil(2*M,t)+(up(up(eps,eps),Z)+1)//2
    if g>=J:return
    us=max(J+up(g,lam),ceil(J,J-up(lam,lam)))
    plus=ceil(6*V,dn(t,t))
    pert=up(ceil(4*U+up(up(T,eps),up(T,eps)),t),ceil(plus,J-up(eps,eps)+2*plus))
    def costs(a,b):
        return max(J+(a+1)//2,(b+1)//2-J+ceil(J,b) if b>J else J),max(J+a,b-J)
    lw,lk=costs(up(Y,J+up(slope,g+pert)),up(Y,up(slope,us+pert)))
    rw,rk=costs(up(Z-y,pert),up(Z-y,us+pert))
    I=div(2*dn(m,J-q),up(T,q)); O=ceil(2*up(M,J-l),dn(t,l))
    F=div(2*n,up(T,H)); G=ceil(2*N,dn(t,h))
    # P, Q and cosh at a distance
    def hyp(x,X):
        a,b=expbox(dn(nu,x))[0],expbox(up(eps,X))[1]
        c,C=(a+div(J,a))//2,(b+ceil(J,b)+1)//2
        # monotone in nu, including denominators
        return div(c-J,up(nu,nu)),ceil(C-J,dn(eps,eps)),div(a-ceil(J,a),2*nu),ceil(b-div(J,b),2*eps),c,C
    i,o,j,p,cy,Cy=hyp(y,Y)
    L,W,u,w,cz,Cz=hyp(z-Y,Z-y)
    a,A,b,B,ct,Ct=hyp(t-Y,T-y)
    R0=ceil(J,l)-J; r0=div(J,q)-J
    a1=a+dn(i,r0)-ceil(W,h); A1=A+up(o,R0)-div(L,H)
    b1=div(J,H)-2*J+dn(nu,dn(j,r0)+div(u,H)-B)
    B1=ceil(J,h)-2*J+up(eps,up(p,R0)+ceil(w,h)-b)
    b1=min(b1,div(J,H)-2*J+dn(eps,dn(j,r0)+div(u,H)-B))
    B1=max(B1,ceil(J,h)-2*J+up(nu,up(p,R0)+ceil(w,h)-b))
    c=b+u+dn(I,i)-up(J+G,W); C=B+w+up(O,o)-dn(J+F,L)
    ef=-Ct-Cz+dn(I,j)+dn(J+F,u)
    eg=-ct-cz+up(O,p)+up(J+G,w)
    F+=dn(ef,eps if ef<0 else nu)
    G+=up(eg,eps if eg>=0 else nu)
    det=dn(b1,c)-max(up(A1,G),up(a1,G))
    if min(a1,b1,c,det)<=0:return
    def resp(x,X,j,J1):
        return (ceil(max(up(G,X if G>=0 else x)-dn(b1,j),up(B1,J1)-dn(F,x if F>=0 else X)),det),
                ceil(max(up(C,X)-dn(a1,j),up(A1,J1)-dn(c,x)),det))
    start=resp(dn(r0,i),up(R0,o),dn(I,i),up(O,o))
    edge=hyp(t-Z,T-z)
    end=resp(*edge[:4])
    if b+u-up(J+ceil(2*N,dn(t,h)),W)<0:return
    if a-ceil(W,h)<0:return
    first=resp(a-ceil(W,h),A-div(L,H),b+u-up(J+ceil(2*N,dn(t,h)),W),B+w-dn(J+div(2*n,up(T,H)),L))
    # middle control, weighted in exponential coordinates
    def middle(x,X,u,w):
        _,_,i,o,_,_=hyp(x//2,(X+1)//2)
        _,_,j,p,_,_=hyp(u//2,(w+1)//2)
        _,_,b,B,_,_=hyp((x+u)//2,(X+w+1)//2)
        *_,c,C=hyp((x-w)//2,(X-u+1)//2)
        return div(2*dn(i,j),C),ceil(2*up(o,p),c),div(b,C),ceil(B,c)
    # difference for denominator is D-tau, may be interval-overestimated
    if t-Y<T-z:return
    x,X,j0,J0=middle(t-Y,T-y,t-Z,T-z)
    _,_,j1,J1=middle(z-Y,Z-y,0,0)
    midcol=resp(x,X,j0+j1,J0+J1)
    last=resp(*middle(t-Z,T-z,0,0))
    left=2*(ceil(up(up(2*M,J-l),Y),t)-2*l)
    right=2*(up(ceil(2*N,t)+H,Z-y)-2*h)
    num=6*S-2*dn(n,n)
    costK=ceil(2*(M-n)+ceil(num,dn(t,h) if num>=0 else up(T,H)),t)
    def arm(L,p,dist,negN,weight,linear):
        z=div(p,dist)
        drop=div(dn(max(0,z-eps),max(0,z-eps)),2*z)
        return up(weight,max(0,L+up(up(dec(2137),eps),dist))),up(up(2*linear,eps),negN-drop)
    ll,kl=arm(left,l,Y,ceil(up(2*M,J-l),t),lw,lk)
    rr,kr=arm(right,h,Z-y,ceil(2*N,t)+H,rw,rk)
    # Direct Schwarzian composition, after removing the self term.
    mass=ceil(4*plus,3*nu)
    th=hyper(dn(t,nu))[7]
    tail=ceil(up(2*plus,2*J-3*th+up(th,up(th,th))),3*nu)
    rightmass=tail+ceil(up(J-dn(nu,nu),up(H,Z-y)),2*J)
    kl=min(kl,up(up(2*lk,eps),mass))
    kr=min(kr,up(up(2*rk,eps),rightmass))
    ll=min(ll,up(up(2*lw,Y),mass))
    rr=min(rr,up(up(2*rw,Z-y),rightmass))
    e=up(T,eps)
    low,_,_,_,_,P,th,_=hyper(e)
    r=dn(low,max(0,n-(up(e,th)+1)//2))
    excess=0
    for ix in range(12):
        x=J*ix//12; X=(J*(ix+1)+11)//12
        excess+=max(0,up(up(X,J+up(M,X)),4*(ceil(J,J+x)-r))-2*J)
    kc=max(0,costK+ceil(up(V,excess),t)+kl+kr+ceil(up(eps,eps),h))
    amax=hyper(dn(t,nu))[1]
    kc=min(kc,kl+kr+ceil(up(12*V,up(amax,J+up(M,amax))),t))
    out=[]
    for zone,cols in enumerate(((start,),(first,midcol,end),(end,last))):
        for P,K in cols:
            A=up(Cy,P+(J if zone==0 else 0))+up(up(up(eps,eps),eps),up(p,K))
            B=up(Cz,P+(J if zone==1 else 0))+up(up(up(eps,eps),eps),up(w,K))
            out.append((q if zone==0 else H if zone==1 else 0)+up(A,ll)+up(B,rr)+up(K,kc))
    weight=ceil(hyp((t-Z)//2,(T-z+1)//2)[5],J+hyp((t-Z)//2,(T-z+1)//2)[5])
    out[-1]=out[-2]+up(weight,max(0,out[-1]-out[-2]))
    return max(out),ll,rr,det





def initial():
    """Exact rational comparisons used in Appendix C (Lemma C.1,
    Lemma C.2 and Proposition C.3, for Theorem 18) of 'The Feigenbaum fixed point at
    the ends of its parameters'. Standard library only. Run: python -B wholeline.py tables
    Every decimal constant of the paper is the exact rational written here."""
    from fractions import Fraction as Q
    if not __debug__:
        raise RuntimeError('run without -O, the checks are assertions')
    def r(num):
        return Q(num,1000)
    def polyexp(x,n):
        """Lower and upper rational bounds for exp(x), 0<x<n+2."""
        term=Q(1); total=term
        for i in range(1,n+1):
            term=term*x/i; total+=term
        return total, total+term*x/(n+1)/(1-x/(n+2))
    def e(l):  # the bound A <= e(l) of the proof of Lemma C.1
        return (1+l*l/(4*(1-l)))/(1-l/4)
    # l < 1/sqrt(3): e(1/sqrt 3) < 1.41, using 0.578 > 1/sqrt(3) and monotonicity of e
    assert 3*r(578)**2>1
    assert e(r(578))<r(1410)
    assert e(Q(1,2))==Q(9,7)<2*r(450)*r(1450)
    assert e(r(450))<r(1240)
    assert r(450)*(r(1240)+Q(45,55))/2<r(470)
    assert 2*r(1450)*r(550)**2>r(450)          # 2(1+l)(1-l)^2 > l at l=.45
    for i,j in [(450,434),(434,428),(428,425)]:
        assert e(r(i))<2*r(j)*(1+r(j))
    b=r(425); a=r(251)
    assert e(b)<r(1210)
    assert b*(r(1210)+b/(1-b))<r(830)
    assert polyexp(r(1660),12)[1]<Q(100,19)    # exp(1.66) < 100/19
    assert polyexp(Q(83,80),11)[0]>r(2820)      # exp(83/80) > 2.82
    for d in (1,2):
        affine=r(190)*(d+r(2820)*((1-Q(83,80))*d+r(1660)))
        assert affine>1+r(415)*(1-Q(5,8)+(d-Q(8,5))*Q(25,64))
    assert r(190)**2<(1-b)*a**2                 # chord of .19/sqrt(R) below P_0
    assert b*(1/(1-a*b)+r(210))<r(570)
    assert (a*b*r(570)/(2*(1-b))+b*b/(1-b)**2)/(1-a*a-b*b)<r(800)
    assert a*b*r(570)/(2*(1-a*b))+(a*a+b*b)*r(800)+b*b/(1-b*a)**2<r(460)
    assert r(7783)**2/100>b*(1+b)               # .7783 > sqrt(l(1+l)) at l=.425
    assert (1+b)*(r(7783)/10-b)**2<r(178)
    print("Distortion, endpoint and derivative comparisons PASS")
    u=r(730)/2+r(270)/3
    assert u==r(455)
    for t in (0,1):
        R=1-b*t
        P=r(190)+r(61)*t
        Z=r(570)+r(460)*a*t
        H=r(1210)*(b*t)**2/2
        M=b+P*Z*H/2
        V=1/R+b*t*(r(800)+1/R**2)+P*Z*(1/b+t/(2*R))
        pos=P*(r(730)+r(270)*a*t)+(r(1210)*b+P*Z)*u/2+r(680)*M+r(178)*u*V
        neg=r(680)*(P+(r(1210)*b+P*Z)/4)+M-r(270)*b*b*t
        print('x =',t,' upper',pos,' lower magnitude',neg)
        assert pos<r([672,971][t])<r(730)+r(270)*t
        assert neg<r([662,675][t])<r(680)
    print("Two-sided bounds of Theorem 18 PASS")


def tables():

    from fractions import Fraction as F
    from math import factorial
    def exp_upper(x):
        assert 0<=x<=2
        return sum(x**i/factorial(i) for i in range(25))+2*x**25/factorial(25)
    prev=0
    for row in bands:
        lo,hi,*data=row
        assert hi==prev
        prev=lo
        lam,t,T,V,y,Y,d,H,l,L,K,R,Q,U,v,C,z,g,s=[F(a,1000) for a in data]
        e=F(7476,1000*lo)
        assert lam*exp_upper(e/2)<1,(lo,'lambda')
        assert 1+lam>exp_upper(F(32,100))
        support=1+e**2/12
        assert support<U and support**2<4*v,(lo,'support')
        if not C:continue
        p=F(9 if lo>=100 else 11 if lo>=60 else 13 if lo>=40 else 15,1000)
        m=F(145,1000)
        h=F(34,10)
        beta=(C/2-1)*(1+m)/(1+lam)
        assert C-beta*l>0
        al=Y*(1+m*h+p*h)
        bl=C+beta*Y+F(42,100)*Y*Y/(1-z*Y)+Y*p*h
        ar=l*p
        br=max(C,C-(C/2-1)*(1+lam*g)*l/2+F(42,100)*l*l/(1+z*l))+ar
        print(lo,*(round(float(i),6) for i in (al,bl,ar,br)))
        for a,b,w,k in [(al,bl,L,K),(ar,br,R,Q)]:
            assert b>1 and 1+a/2<=w and b/2-1+1/b<=w and 1+a<=k and b-1<=k,(lo,a,b,w,k)
    assert prev==4
    print('PASS',len(bands),'closed bands')

    e=F(7476,2000)
    assert 1+e**2/12<F(2165,1000) and (1+e**2/12)**2<4*F(1172,1000)
    assert 1+1/exp_upper(e/2)>exp_upper(F(14,100))

if __name__=='__main__':
    import sys as _s
    MODE='both'; WORST=[0,0]
    _s.stdout=open(argv[1],'w',buffering=1,encoding='utf-8')
    print('MODE both (nu\'=nu and nu\'=0 on every box), all bands, threshold',dec(9999)//10,flush=True)
    if 1:
        count=accepted=0
        previous=0
        for row in bands:
            assert previous==row[1]
            (order,end,lammin,Tlo,Thi,varmax,taulo,tauhi,Dlo,hhi,span,lw,lk,rw,rk,
             support,var0,major,shape,gmin,smax)=row
            previous=order
            if order>=30:
                gmax,gleft,pert=192,145, (9 if order>=100 else 11 if order>=60 else 13 if order>=40 else 15)
                distortion()
            else:
                if order>=20:gmax,gleft,pert=192,145,22
                elif order>=16:gmax,gleft,pert=205,155,29
                elif order>=12:gmax,gleft,pert=230,176,36
                elif order>=8:gmax,gleft,pert=255,208,50
                else:gmax,gleft,pert=370,290,85
                lw,lk,rw,rk=[(v+J//1000-1)//(J//1000) for v in paired()]
            n,m=search()
            count+=n
            accepted+=m
        assert previous==4 and count
        print("visited",count,"accepted",accepted)
        print("worst raw cost unit",WORST[0],"lam",WORST[1],"threshold",dec(9999)//10)
        assert WORST[0]<dec(9999)//10 and WORST[1]<dec(9999)//10
        print("DONE OK two-slope, bands 4..infinity",flush=True)
