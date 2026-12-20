"""AUDIT-2 repair of the Round-4 comparison: exact rational arithmetic.
Replaces the early/late slit terms .32^16 f and .8^16 f by the finite-sum constants
 phi_i(B) = sum_{l=1}^{16} D_l B^{16-l} t_i^l + B^16 (1/(1-B/s_i) + sum_{l>=1} D_l B^l),  phi_0 = B^16,
which are what the kernel of D gives for |y|=B<.89 (the old constants used the B=.89 sums, which are not valid for smaller B).
Everything else is the producer's list of displayed bounds; only exact fractions are used (upward rounding of tails)."""
from fractions import Fraction as Q
def row(s): return list(map(Q,s.split()))
def dot(x,y): return sum(a*b for a,b in zip(x,y,strict=True))
b,c,a=row(".89 .94 .4")
m=16
for root in (False,True):
    k=Q("1.25" if root else "1.6")
    sg=lambda l:((-1)**l if root else 1)
    def D(l):
        u=k*a**l; return u/(1-sg(l)*u)
    def tail(x,L=60):   # sum_{l>L} D_l x^l <= k (a x)^{L+1}/(1-a x)/(1-k a^{L+1})
        return k*(a*x)**(L+1)/(1-a*x)/(1-k*a**(L+1))
    def S(t,x,L=60): return sum(D(l)*(t/x)**l for l in range(1,L+1))+tail(t/x,L)
    def Sb(x,L=60): return sum(D(l)*x**l for l in range(1,L+1))+tail(x,L)
    T=row("1.3 2 2"); Sg=row("1 1.3 2")
    def phi(B):
        out=[B**m]
        for i in range(3):
            reg=sum(D(l)*B**(m-l)*T[i]**l for l in range(1,m+1))
            out.append(reg+B**m*(1/(1-B/Sg[i])+Sb(B)))
        return out
    d=row("2.19 11.6 11.6" if root else "6.13 19.5 19.5"); rr=row("2.75 4.1 4.1" if root else "7 9.4 9.4")
    V=row("1.06 12.254 24.769 23.317" if root else "1.06 16.844 36.243 34.791")
    L=lambda i: Q("3.1") if i<5 else Q("1.62") if i<10 else Q("1.22") if i<16 else Q("1.06")
    g=[Q(1)]
    for j in range(3):
        assert S(T[j],b)+Sb(b)<d[j] and S(T[j],c)+Sb(c)<d[j]
        assert max(S(T[j],Q("1.1"))+Sb(Q("1.1")),S(T[j],Q("1.65"))+Sb(Q("1.65")))<rr[j]
        v=L(16)/(1-b/Sg[j])+sum(D(l)*((T[j]/b)**l*L(16-l)+b**l*L(16)) for l in range(1,61))+L(0)*tail(T[j]/b)+L(16)*tail(b)
        assert v<V[j+1]
        g.append(d[j]+row("16.67 3.62 1.89")[j])
    p32,p8=phi(Q(".32")),phi(Q(".8"))
    cols=[row(".01328 .0012 .01656")]
    if root:
        cols+=[row(x) for x in (".179 .0186 .116",".284 .0227 .602",".264 .0209 .154")]; e=row("1.53 2.54 1.73")
    else:
        cols+=[row(x) for x in (".235 .0236 .187",".418 .0338 .693",".398 .0320 .245")]; e=row("2.1 3.85 2.63")
    for j,col in enumerate(cols):
        P=p32[j]+Q("2.98")*b**m*V[j]
        R=p8[j]+Q("3.15")*(c**m*g[j]+Q("1.85")*b**m*V[j])
        J=Q(".1")/16*(Q(".38")+Q("1.32")/16); K=Q(".0152")/16*(Q(".512")+Q(".98")/16)
        C=Q(".01571")*([1]+rr)[j]+row("0 .06 .521 .074")[j]
        C+=Q("5.52")*Q("3.15")*(Q("4.15")*Q(".47")**m*g[j]+Q("3.15")**2*Q(".445")**m*V[j])
        assert Q("1.02")*(Q(".887")/64*P+J*R)<col[0]
        assert Q("1.02")*K*R<col[1] and C<col[2]
        if j: assert 1+dot(e,col)<e[j-1]
        if root:
            E=Q("1.02")*((Q("1.773")/4+Q(".887")/64)*P+8*J*R)+row("0 1.93 5.55 7.55")[j]
            assert E<row(".28 5.36 11.88 13.49")[j]
    if root:
        u=row("1 .026 .0024 .026")
        assert all(dot(x,u)<y for x,y in zip(zip(*cols),u[1:]))
        assert dot(u,row(".28 5.36 11.88 13.49"))<Q(".8")
        assert dot(e,row(".695 .305 .076"))<2
    else:
        assert dot(e,cols[0])<Q(".077")<Q(".9")**16
    print("PASS (corrected)", "real" if root else "band")
