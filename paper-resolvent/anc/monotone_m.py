import numpy as np
b,c,a=.89,.94,.4
Mlist={False:np.array([[.235,.418,.398],[.0236,.0338,.0320],[.187,.693,.245]]),
       True:np.array([[.179,.284,.264],[.0186,.0227,.0209],[.116,.602,.154]])}
plist=np.array([.01328,.00120,.01656])
def make(root,m,corrected=True):
    k=1.25 if root else 1.6
    sg=(lambda l:(-1)**l) if root else (lambda l:1)
    D=lambda l: k*a**l/(1-sg(l)*k*a**l)
    t=[1.3,2,2]; s=[1,1.3,2]
    Hs=lambda ti,B: sum(D(l)*((ti/B)**l+B**l) for l in range(1,400))
    d=[Hs(ti,b) for ti in t]
    Lh=lambda h: 3.1 if h<5 else 1.62 if h<10 else 1.22 if h<16 else 1.06
    V=[1.06]+[1.06/(1-b/s[i])+sum(D(l)*((t[i]/b)**l*Lh(max(16-l,0))+b**l*1.06) for l in range(1,400)) for i in range(3)]
    g=[1]+[Hs(t[i],c)+1/(1-c/s[i]) for i in range(3)]
    f=[1]+[d[i]+1/(1-b/s[i]) for i in range(3)]
    def phi_unused(B):
        v=[1.0]
        for i in range(3):
            v.append(sum(D(l)*(t[i]/B)**l for l in range(1,m+1))+1/(1-B/s[i])+sum(D(l)*B**l for l in range(1,400)))
        return v
    def psi(B):   # B^m * f^{(B)}  (stable)
        v=[B**m]
        for i in range(3):
            reg=sum(np.exp(np.log(k)+l*np.log(a)-np.log(1-sg(l)*k*a**l)+(m-l)*np.log(B)+l*np.log(t[i])) for l in range(1,m+1))
            v.append(reg+B**m*(1/(1-B/s[i])+sum(D(l)*B**l for l in range(1,400))))
        return v
    p32=psi(.32) if corrected else [.32**m*x for x in f]
    p8=psi(.8) if corrected else [.8**m*x for x in f]
    rp=[max(Hs(ti,1.1),Hs(ti,1.65)) for ti in t]
    Jx=lambda x: np.exp(-m*x)/m*(np.sqrt(x)+1/(2*m*np.sqrt(x)))
    Ival=.01571; T=[0,.060,.521,.074]
    res=[]
    for j in range(4):
        P=p32[j]+2.98*b**m*V[j]
        R=p8[j]+3.15*(c**m*g[j]+1.85*b**m*V[j])
        C=.825**(m-16)*(Ival*([1]+rp)[j]+T[j])+5.52*3.15*(4.15*.47**m*g[j]+3.15**2*.445**m*V[j])
        res.append((1.02*(.887*m**-1.5*P+Jx(.144)*R),1.02*Jx(.262)*R,C))
    return np.array(res)
for root in (False,True):
    bad=0; worstp=0
    for m in list(range(16,400))+[500,800,1200]:
        r=make(root,m)
        p=r[0]; M=r[1:].T
        if np.any(M>Mlist[root]*(1+1e-12)): bad+=1; print('M exceeds list at m',m,np.max(M-Mlist[root]))
        worstp=max(worstp,np.max(p/plist/.9**(m-16)))
    print('root' if root else 'band','m=16..399, 500, 800, 1200: matrices exceeding listed M:',bad,' max p_m/(listed p .9^(m-16)) =',worstp)
