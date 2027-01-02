"""Finite inequalities (4) and (9) of PROOF.md. For the later verification run.

Use Python 3.13 -I verify.py FRESH_DIRECTORY PANEL [PANEL ...].
The separate profile proof must be run on the same freshly generated graphs.
The digest comparison links inputs only. It does not verify that proof.
"""
import hashlib
import json
import math
import sys
from fractions import Fraction as F
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, "C:/Users/seanl/Documents/Codex/2026-10-11/plea/work/pylibs")
from flint import arb as R, acb as Z, arb_mat as Mat, acb_mat as CMat, ctx

ctx.prec = 320
ctx.threads = 1
BREAKS = (0, 6, 15, 30, 55, 85, 130, 180, 225, 275)
N, G, H = 96, 96, 951
ZERO, ONE = R(0), R(1)
PI = R.pi()
P = [R(x)/100 for x in (5, 70, 300, 25)]
IND = [1, 3] + list(range(4, 33, 2))  # twice each n


def require(test, why):
    if not test:
        raise ArithmeticError(why)


def drow(c):
    # d/dx of the expansion in T_j(2x-1), in the same basis.
    v = [0] * (len(c)-1)
    for j in range(1, len(c)):
        for k in range(j-1, -1, -2):
            v[k] += (2 if k == 0 else 4)*j*c[j]
    return v


def check_geometry(raw):
    # Integer coefficients with common denominator 2^184.
    den = 2**184
    def factor(a, j):
        return (a**j+a**(-j))/2
    pu = [factor(F(5), k) for k in range(24)]
    px = [factor(F(12, 5), j) for j in range(28)]
    def weight(A):
        return sum(pu[k]*sum(abs(c)*px[j] for j, c in enumerate(row))
                   for k, row in enumerate(A))
    q = [row[0] for row in raw]
    w = [row[2:] for row in raw]
    require(33*den <= 1000*q[0] <= 77*den, "q center")
    require(100*sum(t*abs(c) for t,c in zip(pu[1:],q[1:])) < 21*q[0], "q variation")
    require(5*sum(t*abs(sum(row[1::2])) for t,row in zip(pu,w)) < den, "end difference")
    w = list(map(drow,w))
    c = w[0][0]
    require(318*den < 1000*c < 393*den, "p' center")
    require(100*(weight(w)-c) < 11*den, "p' variation")
    for i, bound in enumerate([19, 8, 4], 2):
        w = list(map(drow,w))
        require(100*weight(w) < bound*den, "derivative %d" % i)


def cheb(t, n):
    h = [ONE, t]
    for i in range(2, n):
        h.append(2*t*h[-1]-h[-2])
    return h[:n]


def gauss(n):
    for i in range(n):
        x,w = R.legendre_p_root(n, i, weight=True)
        yield (1+x)/2, w/2


def spline(u, i):
    rows = ((1,0,0,-10,15,-6), (0,1,0,-6,8,-3),
            (0,0,ONE/2,-R(3)/2,R(3)/2,-ONE/2))
    return [sum(row[k]*math.perm(k,i)*u**(k-i) for k in range(i,6)) for row in rows]


def powers(z):
    v = [ONE]
    for j in range(32):
        v.append(v[-1]*z)
    return [v[k] for k in IND]


def parameter_arrays(raw, u):
    q,center,*p = (Mat([cheb(u,24)])*raw).entries()
    L = -q.log()
    p0 = sum(p[::2])-sum(p[1::2])
    D = 2*L*(sum(p)-p0)
    co = [p]
    for _ in range(4):
        co.append(drow(co[-1]))
    jets = Mat([row+[ZERO]*(28-len(row)) for row in co])*SPATIAL
    def columns(i):
        t = 2*L*(jets[0,i]-p0)
        a, a2, a3, a4 = [2*L*jets[j,i] for j in range(1,5)]
        l = a2/a
        g = a3/a
        B = a4/a-4*l*g+3*l**3
        left = powers((-t/2).exp())
        right = powers(((t-D)/2).exp())
        m = MON[i]
        E = [((1-k)*t).exp() for k in range(8)]
        rows = []
        for j in range(4):
            if j == 0:
                h = [a*val for val in m[0]]
            elif j == 1:
                h = [b+l*v for b,v in zip(m[1],m[0])]
            elif j == 2:
                h = [(b+l*y+(g-l*l)*v)/a for b,y,v in zip(m[2],m[1],m[0])]
            else:
                h = [(b+(2*g-3*l*l)*y+B*v)/(a*a) for b,y,v in zip(m[3],m[1],m[0])]
            base = [(1-k)**j*E[k]-qp[k]*h[k] for k in range(8)]
            base.append(h[1] - ([t, ONE, ZERO, ZERO][j]/L))
            rows.append(base+h+[ZERO]+[v*s for v,s in zip(left,NEG[j])]
                        +[v*s for v,s in zip(right,POS[j])])
        return a, rows
    qp = [q**(k-1) for k in range(8)]
    # Each row is [Y_0 (9 entries), Y_1 (9 entries), V (34 entries)].
    # Y = Y_0 + mu Y_1. No scalar penalties have been added yet.
    rows, weights = [], []
    for i in range(G):
        a, rr = columns(i)
        rows.extend(rr)
        weights.extend([a*WG[i]*pj/(2*PI) for pj in P])
    sh = L-D/2
    for i, sign in [(G, -1), (G+1, 1)]:
        # 6-point Gauss is exact here (products of quintics).
        end = Mat(columns(i)[1][:3])
        basis = Mat([[val*sign**(j+k)*sh**(k-j) for k,val in enumerate(s)]
                     for j,s,w in SPLINE])
        rows.extend((basis*end).tolist())
        weights.extend([sh*P[j]*w/(2*PI) for j,s,w in SPLINE])
    # Compress all spatial rows before introducing the spectral parameter.
    XY = Mat([[w*t for t in row[:18]] for row,w in zip(rows,weights)]).transpose()*Mat(rows)
    jn = [c*v/(1-q**k) for c,v,k in zip(ABS_C,powers((D-L).exp().sqrt()),IND)]*2
    cost = sum(w*sum(z*z*j for z,j in zip(row[18:],jn)) for w,row in zip(weights,rows))
    X = XY.tolist()
    V = [row[18:] for row in X]
    B = Mat([[z*j for z,j in zip(row,jn)] for row in V])*Mat(V).transpose()
    def components(A, penalty):
        # coefficient at mu^0, then at mu^1. The latter's transpose multiplies mu^-1.
        d0 = [[A[i,j]+A[i+9,j+9] for j in range(9)] for i in range(9)]
        d1 = [[A[i,j+9] for j in range(9)] for i in range(9)]
        if penalty:
            for i in range(9):
                d0[i][i] += ONE/10**8
            d0[8][8] += R(2001)/10
            d1[8][8] -= 100
        return Mat(d0+d1).entries()
    return components(XY,True)+components(B,False)+[cost]


def cosine_table(n):
    return [(PI*i/(2*n)).cos() for i in range(4*n)]


def roots_basis(n, degree_count):
    # (n, degree_count) evaluation at roots of T_n
    cs = cosine_table(n)
    return Mat([[cs[((2*i+1)*k) % (4*n)] for k in range(degree_count)] for i in range(n)])


def coeff_map(n):
    a = roots_basis(n,n).transpose()*(R(2)/n)
    for j in range(n):
        a[0,j] = ONE/n
    return a


def setup():
    global POINTS, WG, MON, SPATIAL, SPLINE, NEG, POS, ABS_C, NODES, UP, DOWN, PHASES, TRANS
    grid = list(gauss(G))
    POINTS = [x for x,w in grid]+[ZERO,ONE]
    WG = [w for x,w in grid]
    MON = [[[math.perm(k,j)*(ONE if k==j else x**(k-j)) if k>=j else ZERO
             for k in range(8)] for j in range(4)] for x in POINTS]
    SPATIAL = Mat([cheb(2*x-1,28) for x in POINTS]).transpose()
    SPLINE = [(i,spline(x,i),w) for x,w in gauss(6) for i in range(4)]
    NEG = [[(-R(k)/2)**j for k in IND] for j in range(4)]
    POS = [[(R(k)/2)**j for k in IND] for j in range(4)]
    ABS_C = [R(39)/8, R(5)/8]+[R(2)/(n*(n*n-1)) for n in range(2,17)]
    NODES = [(PI*(2*i+1)/(2*N)).cos() for i in range(N)]
    UP = roots_basis(H,N)*coeff_map(N)
    DOWN = coeff_map(H)
    angles = [PI*m/9 for m in range(10)]
    PHASES = [Z(t.cos(),t.sin()) for t in angles]
    x = [(1-t.cos())/2 for t in angles]
    TRANS = Mat([[math.comb(9,k)*(v**k if k else ONE)*((1-v)**(9-k) if k<9 else ONE)
                 for k in range(10)] for v in x]).inv().transpose()


def determinant_values(row):
    a,b,k,h = [CMat(9,9,row[i:i+81]) for i in range(0,324,81)]
    bt, ht = b.transpose(), h.transpose()
    values = []
    for z in PHASES:
        m = a+b*z+bt*z.conjugate()
        r = k+h*z+ht*z.conjugate()
        # Jacobi's formula, with a certified solve. Matrices are positive by (10).
        y = m.solve(r)
        det = m.det()
        value = det*(BUDGET-row[-1]+sum(y[j,j] for j in range(9)))
        # R3: the value is real; its imaginary enclosure must contain 0.
        require(value.imag.contains(0), "imaginary part excludes 0")
        global IMAG
        IMAG = max(IMAG, float(value.imag.abs_upper()))
        values.append(value.real)
    return values


def panel(i):
    name = SOURCE/("clock-%d.json" % i)
    raw = name.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    # R3: no digest guard here. The graph digest is recorded and the final audit (certAudit.py)
    # requires it to equal the digest bound into the profile receipts produced by our own full
    # profile runs (tube, domain, inverse, refined, clock_audit) on the same files.
    graph = json.loads(raw)
    require(graph["panel"][:2] == list(BREAKS[i:i+2]) and graph["bits"] == 184, "panel scale")
    data = graph["coeff"]
    require(len(data)==24 and all(len(row)==30 and all(type(t) is int for t in row)
                                   for row in data), "coefficient shape")
    check_geometry(data)
    A = Mat(data)*(ONE/2**184)
    samples = Mat([parameter_arrays(A,u) for u in NODES])
    high = UP*samples
    values = Mat([determinant_values([high[j,k] for k in range(325)]) for j in range(H)])
    results = (DOWN*(values*TRANS)).transpose().tolist()
    lower = []
    for j, row in enumerate(results):
        margin = row[0]-sum(t.abs_upper() for t in row[1:])
        require(margin > 0, "comparison (%d, %d)" % (i,j))
        lower.append(str(margin.lower()))
    rec = dict(panel=i, graph=digest, budget=str(BUDGET.mid()),
               script=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               prec=ctx.prec, lower=lower, max_abs_imag=IMAG)
    print(json.dumps(rec), flush=True)
    if OUT is not None:
        dst = OUT / ("E-%d.json" % i)
        tmp = dst.with_suffix(".tmp")
        tmp.write_text(json.dumps(rec, sort_keys=True), encoding="ascii")
        tmp.replace(dst)


IMAG = 0.0
BUDGET = R(3)/5
OUT = None
if __name__ == "__main__":
    # certE.py SOURCE_DIR OUT_DIR|- BUDGET_NUM/BUDGET_DEN PANEL [PANEL ...]
    # The proof uses BUDGET 3/5; any other budget is a negative control.
    require(len(sys.argv)>=5, "supply source dir, out dir, budget, panels")
    SOURCE = Path(sys.argv[1])
    require(SOURCE.is_absolute() and SOURCE.is_dir(), "invalid certificate directory")
    require("HYPERBOLIC-MIDDLE" not in str(SOURCE.resolve()), "regenerate profile data")
    OUT = None if sys.argv[2] == "-" else Path(sys.argv[2])
    bn, bd = map(int, sys.argv[3].split("/"))
    BUDGET = R(bn)/bd
    todo = list(map(int,sys.argv[4:]))
    require(todo and len(set(todo))==len(todo) and all(0<=i<9 for i in todo), "supply panel indices 0..8")
    setup()
    for ip in todo:
        panel(ip)
    print("CHECKED",todo,flush=True)

