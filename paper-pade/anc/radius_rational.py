"""Theorem 20(a), radius 1/8: exact rational checks of the tree inequality C(1,1.82) < 1.051
and of the inequalities (k:eq-Gnum) of the paper. The paper's kappa is a below.
No external packages. The final product-norm controls are a sanity check only."""
from fractions import Fraction as F
from math import comb

def series(x):
    assert 1 <= x <= 2
    t = (x-1)/(x+1)
    return 2*sum(t**j/j for j in range(1, 25, 2))

def log_mid(x):
    # 2 sum_{j odd} t^j / j. The discarded tail is < 1e-12
    # since 2*(1/3)^25 / (25*(1-1/9)) < 1e-12.
    x = F(x)
    assert x > 0
    m = 0
    while x >= 2:
        x /= 2
        m += 1
    while x < 1:
        x *= 2
        m -= 1
    assert abs(m) < 50
    return series(x) + m*series(F(2))

def lo(x):
    return log_mid(x) - F(1,10**9)
def hi(x):
    return log_mid(x) + F(1,10**9)

cuts = [115376, 104106, 101308, 100464, 100178, 100781, 102256,
        101663, 102929, 107346, 105195, 104512, 105973, 109857,
        108248, 111758, 129291, 119323, 116693, 115865, 117640,
        122408, 120426, 124762, 141672, 133071, 130633, 135987,
        152536, 145315, 161813]
it = iter(cuts)
def cost(i,j,depth):
    ell = j-i
    if not depth:
        return ell*(1+hi(2*(j+ell)/ell))
    v = F(next(it),100000)
    assert i < v < j
    node = (v*hi(1+ell/v)+ell*hi(1+v/ell))/2
    left = cost(i,v,depth-1)
    right = cost(v,j,depth-1)-F('4.09')*(v-i)
    return node+max(left,right)

x, beta, R, rho, p = map(F, ['.82','.72','5.78','.238','.002'])
C = cost(F(1),1+x,5)
assert next(it,None) is None
assert C < F('1.051')
E = hi(1+beta**2)/2
A = (1+x)*(hi(1+beta**-2)/2-lo(1-rho))
q2 = beta**2+R**-2
a_lo = lo(R)-hi(q2)/2
a_hi = hi(R)-lo(q2)/2
D_lo = 2*lo(8)-hi(q2)-2*p
checks = {
    '2 log 8 - h - u': 2*lo(8)-hi(R/rho),
    'positive exponent kappa': a_lo,
    'D_0 + 2 log beta - 4.09': D_lo+2*lo(beta)-F('4.09'),
    'D_0 - kappa - A_* - 1.051 - xE': D_lo-a_hi-A-F('1.051')-x*E,
    'x kappa - E - A_*': x*a_lo-A-E,
    'x h - u': x*lo(R)+lo(rho),
}
print('Upper bound on the tree cost (rounded for display)',float(C))
for name,value in checks.items():
    assert value > 0, name
    print(name, 'lower margin >',int(value*10**6)/10**6)

# Exact finite controls of the product inequalities in the weighted norm.
def norm2(u,deg):
    return sum(F(c*c,comb(deg,k))*beta**(-2*k) for k,c in enumerate(u))
def mul(u,v):
    a = [0]*(len(u)+len(v)-1)
    for i,s in enumerate(u):
        for j,t in enumerate(v):
            a[i+j] += s*t
    return a
count=0
for m in range(9):
    for l in range(9):
        for seed in range(1,7):
            u=[(seed*(k+3)+k*k)%13-6 for k in range(m+1)]
            v=[(seed*(k+2)-3*k*k)%11-5 for k in range(l+1)]
            if seed%2:
                v[-1]=0
            a=norm2(u,m)*norm2(v,l)
            b=norm2(mul(u,v),m+l)
            assert a/comb(m+l,l) <= b <= a
            count+=1
print(count,'weighted product controls passed')

