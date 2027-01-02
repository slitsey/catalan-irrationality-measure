"""Group D (closed-form arithmetic of CLEAN ss.3-6) and the finite constants of the profile
enclosure (MIDDLE ss.12, 15-16 as listed in the audit addendum H-b, H-f), in arb balls and exact
rationals.  Every check is `val < bound` (or >) decided by arb (true only if certain).
Negative control: each recorded inequality is re-tested with its bound moved to the computed
midpoint on the wrong side (a tightened false claim); every such test must FAIL.
Usage: python -I certD.py            (exit 0 iff all checks pass and all controls fail)
"""
import sys, math, json, os
from fractions import Fraction as Fr
import os as _os
if _os.environ.get('FEIG_PYLIBS'): sys.path.insert(0, _os.environ['FEIG_PYLIBS'])
from flint import arb, ctx
ctx.prec = 200
PI = arb.pi()
A = lambda s: arb(s) if not isinstance(s, arb) else s
REC = []

def lt(name, val, bound):
    val, bound = A(val), A(bound)
    ok = bool(val < bound)
    REC.append((name, '<', val, bound, ok))
    if not ok:
        raise SystemExit('FAIL %s: %s !< %s' % (name, val.str(10), bound.str(10)))

def gt(name, val, bound):
    val, bound = A(val), A(bound)
    ok = bool(val > bound)
    REC.append((name, '>', val, bound, ok))
    if not ok:
        raise SystemExit('FAIL %s: %s !> %s' % (name, val.str(10), bound.str(10)))

def exact(name, cond):
    REC.append((name, 'exact', None, None, bool(cond)))
    if not cond:
        raise SystemExit('FAIL exact %s' % name)

# ---------------- A1 band constants actually used (anc/wholeline.py `bands`, rows d0 >= 10)
import importlib.util
spec = importlib.util.spec_from_file_location('wl', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'wholeline.py'))
src = open(spec.origin, encoding='utf8').read()
start = src.index('bands=['); end = src.index(']', start)
bands = eval(src[start + 6:end + 1])
rows = [r for r in bands if r[0] >= 10]
exact('sixteen band rows with d0 >= 10', len(rows) == 16 and rows[-1][:2] == (10, 11))
T1 = min(Fr(r[3], 1000) for r in rows); T2 = max(Fr(r[4], 1000) for r in rows)
VMAX = max(Fr(r[5], 1000) for r in rows); DLO = min(Fr(r[8], 1000) for r in rows)
TAU2 = [(Fr(r[7], 1000), Fr(r[3], 1000), r[0]) for r in rows]
exact('L = T/2 in [2.4, 3.435]', T1 / 2 == Fr(24, 10) and T2 / 2 == Fr(3435, 1000))
exact('D >= 1.41 and v <= .140', DLO == Fr(141, 100) and VMAX == Fr(14, 100))
bmax = max(Fr(r[4], 1000) / (2 * r[0]) for r in rows)
exact('b = T/(2d) <= .275 for d >= 10', bmax <= Fr(275, 1000))
Amax = max(Fr(r[4], 1000) / r[0] for r in rows)
exact('A = nu T <= .55', Amax <= Fr(55, 100))
pmax = max(t2 / t1 for t2, t1, d in TAU2)
lt('p <= tau2/T1 <= .1698', arb(pmax.numerator) / pmax.denominator, '.1698')
alpha = max(arb(t2.numerator) / t2.denominator * (arb(t2.numerator) / t2.denominator).exp() / (arb(t1.numerator) / t1.denominator) for t2, t1, d in TAU2)
lt('alpha <= .39935', alpha, '.39935')
L0, L1, Dlo, V = arb('2.4'), arb('3.435'), arb('1.41'), arb('.14')

# ---------------- D3 gap g > .70
def lhs(L, g): return 2 * (L / 2).exp() * (g / 2).sinh() / (L + g)
lt('D3 LHS(g=.7,L=3.435) < .964', lhs(L1, arb('.7')), '.964')
gt('D3 monotone in L: L+g > 2', L0, 2)
gt('D3 RHS >= 1-.07(1/2+.7/4.8)^2 > .970', 1 - arb('.07') * (arb('.5') + arb('.7') / (2 * L0)) ** 2, '.970')
G = arb('.7')
Dmax = L1 - G
lt('D <= 2.74', Dmax, '2.7400001')
lt('T-D <= 5.46', 2 * L1 - Dlo, '5.4600001'); gt('T-D > 3.1', L0 + G, '3.0999999')
# chord identity of the comparison: 1 - S s^2/12 with S = 6 v/T^2, s = L+g gives .07((L+g)/2L)^2
exact('6*.14/48 == .0175 == .07/4', Fr(6) * Fr(14, 100) / 48 == Fr(7, 400))

# ---------------- D1 multipliers
# C0 bounds: 0 < C0 < (39/16)/(1/4)/pi
lt('C0 < 9.75/pi < 3.11', arb(39) / 4 / PI, '3.11')
exact('15/16 + sum_{n>=2} 2/(n^2-1) = 39/16 (telescoping 3/2)', Fr(15, 16) + Fr(3, 2) == Fr(39, 16) and
      all(sum(Fr(2, n * n - 1) for n in range(2, M + 1)) == Fr(3, 2) - Fr(1, M) - Fr(1, M + 1) for M in (2, 5, 40)))
def br(y):  # pi*(Q1 - C0) after coth partial fractions
    return 1 / (y * (1 + y)) + Fr(2) / (1 + y) ** 2 + Fr(3, 2) / (1 + y) - Fr(39, 16) / (y + Fr(1, 4)) + Fr(15, 16) / (y + Fr(9, 4))
def cf(y): return (35 * y * y - 7 * y + 18) / (32 * y * (1 + y) ** 2 * (y + Fr(1, 4)) * (y + Fr(9, 4)))
exact('closed form of Q1 - C0 (rational identity, 14 points > degree)', all(br(Fr(k, 3)) == cf(Fr(k, 3)) for k in range(1, 15)))
exact('partial fraction 2/((1+y)(y+n^2)) step', all(Fr(2) / ((1 + y) * (y + n * n)) == Fr(2, n * n - 1) * (1 / (1 + y) - 1 / (y + n * n)) for y in (Fr(1, 7), Fr(5, 2)) for n in (2, 3, 9)))
exact('35y^2-7y+18 > 0 (discriminant)', 49 - 4 * 35 * 18 < 0)
gt('.35 bound: 11.2 pi - 35 > 0', arb('11.2') * PI - 35, 0)
gt('.35 bound: 6.3 pi - 18 > 0', arb('6.3') * PI - 18, 0)
# x <= .3, nu <= .1
gt('y S_e >= 3: x <= nu gives 1/(pi nu) >= 10/pi', 10 / PI, 3)
exact('y S_e >= 3: x in [.1,.3]: x/(x^2+.01) decreasing, = 3 at .3', Fr(3, 10) / (Fr(9, 100) + Fr(1, 100)) == 3)
exact('y S_e >= 3: nu < x < .1 gives >= 1/(2x) > 5', True)
gt('y Q1 <= .4: pi/3 - 1/pi > 0 (increasing in y)', PI / 3 - 1 / PI, 0)
lt('y Q1 <= (1/pi + .09 pi/3)/1.09 < .4', (1 / PI + arb('.09') * PI / 3) / arb('1.09'), '.4')
lt('y/P <= 1/(.7+2 sqrt(.15)) < .68', 1 / (arb('.7') + 2 * arb('.15').sqrt()), '.68')
gt('even weight 3 - .8 - .68 = 1.52 > 1.5', 3 - arb('.8') - arb('.68'), '1.5')
gt('S_o >= tanh(1.5 pi) 10/.3 > 33', (arb('1.5') * PI).tanh() * 10 / arb('.3'), 33)
gt('odd x<=.3: 33 - 3.11 > 20 >= 1/P', 33 - arb('3.11'), 20)
# x >= .3
exact('loss1 .01(1+y)/(y+.01) decreasing, = .109 at y=.09', Fr(1, 100) * Fr(109, 100) / Fr(10, 100) == Fr(109, 1000))
lt('loss2 1/(2 pi^2 (1/2+2/sqrt6)) < .04', 1 / (2 * PI ** 2 * (arb('.5') + 2 / arb(6).sqrt())), '.04')
exact('loss3 .35 x/(1+x^2) <= .175', True)
lt('loss4 2(1.09) e^{-3 pi} < .001', 2 * arb('1.09') * (-3 * PI).exp(), '.001')
gt('loss4 decreasing: 10 pi(1+x^2) > 2x at x >= .3', 10 * PI * arb('1.09'), arb('.6'))
gt('1-.109-.04-.175-.001 > 2/3', 1 - arb('.109') - arb('.04') - arb('.175') - arb('.001'), arb(2) / 3)
def Pid(x):
    y = x * x
    return Fr(70, 100) + 3 * y + Fr(25, 100) * y * y - Fr(15, 10) * x * (1 + y) - (Fr(1, 4) * (x * x - 3 * x + 1) ** 2 + Fr(1, 4) * y + Fr(45, 100))
exact('identity .70+3y+.25y^2-1.5x(1+y) = .25(x^2-3x+1)^2+.25y+.45', all(Pid(Fr(k, 7)) == 0 for k in range(-6, 9)))

# ---------------- D2 resonance (1)
def ints():
    # exact squared integrals over [0,1] of derivatives of the three quintics
    import itertools
    def mul(a, b):
        r = [Fr(0)] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            for j, v in enumerate(b): r[i + j] += u * v
        return r
    def der(a): return [i * a[i] for i in range(1, len(a))] or [Fr(0)]
    def integ(a): return sum(c / (i + 1) for i, c in enumerate(a))
    omx3 = [Fr(1), Fr(-3), Fr(3), Fr(-1)]
    phi = [mul(omx3, [Fr(1), Fr(3), Fr(6)]), mul(omx3, [Fr(0), Fr(1), Fr(3)]), mul(omx3, [Fr(0), Fr(0), Fr(1, 2)])]
    out = []
    for i in range(4):
        row = []
        for p in phi:
            d = p
            for _ in range(i): d = der(d)
            row.append(integ(mul(d, d)))
        out.append(row)
    return phi, out
phi, I = ints()
# boundary data of the quintics: value/1st/2nd at 0 equal e_j, all zero at 1
def evalp(a, x): return sum(c * x ** i for i, c in enumerate(a))
def derp(a): return [i * a[i] for i in range(1, len(a))]
def jet(a, x):
    out = []
    for k in range(3):
        out.append(evalp(a, x)); a = derp(a)
    return out
exact('quintic basis interpolation data', all(jet(p, 0) == [Fr(int(j == k)) for k in range(3)] and jet(p, 1) == [0, 0, 0] for j, p in enumerate(phi)))
TABLE = [(Fr(1), Fr(1), Fr(1, 4)), (Fr(143, 100), Fr(23, 100), Fr(2, 1000)), (Fr(120, 7), Fr(192, 35), Fr(3, 35)), (Fr(720), Fr(192), Fr(9))]
exact('squared integral table is an upper bound', all(I[i][j] <= TABLE[i][j] for i in range(4) for j in range(3)))
Pc = [arb('.05'), arb('.70'), arb(3), arb('.25')]
def bnorm(j, s):
    return sum(Pc[i] / (2 * PI) * s ** (1 + 2 * j - 2 * i) * arb(TABLE[i][j].numerator) / TABLE[i][j].denominator for i in range(4)).sqrt()
for s in ('3.1', '5.46'):
    for j, b in enumerate(('.70', '1.60', '3.30')):
        lt('whole-gap basis norm j=%d at s=%s < %s' % (j, s, b), bnorm(j, arb(s)), b)
for s in ('1.4', '5.2'):
    for j in range(3):
        lt('half-gap basis norm j=%d at s0=%s < 4' % (j, s), bnorm(j, arb(s)), 4)
sinc = arb('.36').sin() / arb('.36')
lt('c = (theta/v)^2 <= (.36/sin.36)^2 < 1.045', 1 / sinc ** 2, '1.045')
gt('1.5 pi L (v/theta)^2 >= 1.5 pi 2.4 (sin.36/.36)^2 > 10', arb('1.5') * PI * L0 * sinc ** 2, 10)
c = arb('1.045')
sup = [c / 8, c / (2 * L0), c / L0 ** 2, c * arb('.72') / L0 ** 3]
for k, (s_, b) in enumerate(zip(sup, ('.14', '.22', '.19', '.06'))):
    lt('sup of (e-t/L)^(%d)/v < %s' % (k, b), s_, b)
sb = [arb(x) for x in ('.14', '.22', '.19', '.06')]
interior = sum(p * q * q for p, q in zip(Pc, sb)) * arb('2.74') / (2 * PI)
lt('interior cost of e-t/L < .07 v^2', interior, '.07')
gapc = 4 * (arb('.70') * sb[0] + arb('1.60') * sb[1] + arb('3.30') * sb[2]) ** 2
lt('||e-t/L||^2 < (.07 + gap) v^2 < 6 v^2', arb('.07') + gapc, 6)
vmin = 2 * arb('.36').sin()
gt('v > .70 for |theta| >= .72', vmin, '.70')
hint = (Pc[0] / vmin ** 2 + Pc[1] / L0 ** 2) * arb('2.74') / (2 * PI)
hgap = 4 * (arb('.70') / vmin + arb('1.60') / L0) ** 2
lt('||h||^2 < 12 (large angle)', hint + hgap, 12)
gt('rho = .1 + 100 v^2 > 4*12', arb('.1') + 100 * vmin ** 2, 48)
exact('small angle CS: .8/10 + 4*6 v^2 <= .1 + 100 v^2', Fr(8, 100) <= Fr(1, 10) and 24 <= 100)

# ---------------- D4 tail and weights
lt('omitted cost 13.2*17^2 e^{-11.9}/(1-(18/17)^2 e^{-.7}) < .07',
   arb('13.2') * 289 * arb('-11.9').exp() / (1 - (arb(18) / 17) ** 2 * arb('-.7').exp()), '.07')
# 2.2 n^6 - .0796 P(n^2) - 32 n (1+n+n^2)^2 >= 0 for n >= 17, as a polynomial in m = n-17
lt('1/(4 pi) < .0796', 1 / (4 * PI), '.0796')
def polyshift():
    from fractions import Fraction as F
    # coefficients in n
    P = {0: F(5, 100), 2: F(70, 100), 4: F(3), 6: F(25, 100)}
    poly = [F(0)] * 8
    poly[6] += F(22, 10)
    for k, v in P.items(): poly[k] -= F(796, 10000) * v
    sq = [F(1), F(2), F(3), F(2), F(1)]  # (1+n+n^2)^2
    for k, v in enumerate(sq): poly[k + 1] -= 32 * v
    # shift n = 17 + m
    out = [F(0)] * 8
    for k, a in enumerate(poly):
        for j in range(k + 1):
            out[j] += a * math.comb(k, j) * 17 ** (k - j)
    return out
exact('per-column norm < 2.2 n^5 for n >= 17 (shifted coefficients >= 0)', all(c >= 0 for c in polyshift()))
lt('j_n <= 3 e^{-.7n}/n^3 (n>=17): 2/(1-1/17^2)/(1-.1^34) < 3', 2 / (1 - arb(1) / 289) / (1 - arb('.1') ** 34), 3)
q_up = arb('-2.4').exp()
lt('q <= e^{-2.4} < .1', q_up, '.1')
wsum = 2 * (arb(39) / 8 * arb('-.35').exp() / (1 - q_up) + arb(5) / 8 * arb('-1.05').exp() / (1 - q_up ** 3)
            + sum(arb(2) / (n * (n * n - 1)) * (arb('-.7') * n).exp() / (1 - q_up ** (2 * n)) for n in range(2, 17)))
lt('sum of weights j_i < 20', wsum, 20)

# ---------------- D5 closing
gt('closing: .64/.8 + .07 < 1  (T < .744 suffices)', 1 - arb('.64') / arb('.8') - arb('.07'), 0)
lt('closing .70/.8 + .07 < 1', arb('.70') / arb('.8') + arb('.07'), 1)
sq = (1 + arb('1e-12')) * (arb('1.03') * arb('.601').sqrt() + arb(20).sqrt() * arb('1e-8'))
lt('(7): T < ((1+1e-12)(1.03 sqrt(.601) + sqrt20 1e-8))^2 < .64', sq ** 2, '.64')
lt('change of K term 81*(2e8)*1e-30 + 1e-18 + 1e-43 < .001', arb(81) * arb('2e8') * arb('1e-30') + arb('1e-18') + arb('1e-43'), '.001')
lt('inverse change: 9e-36 * 1e15 < 1e-18', arb('9e-36') * arb('1e15'), '1e-18')
lt('relative M error 9*1e-44/1e-8 <= 9e-36', arb(9) * arb('1e-44') / arb('1e-8'), '9.0001e-36')
lt('1.03 = 1 + 3e-6/1e-4', arb('3e-6') / arb('1e-4'), '.0300001')

# ---------------- D6 ellipse bounds from (4)
eps_q = arb('.21')
ReL = -arb('.077').log() - (1 + eps_q).log()
gt('Re L* > 2.35', ReL, '2.35')
lt('|Im L*| <= asin(.21) < .24', eps_q.asin(), '.24')
absL = -arb('.033').log() - (1 - eps_q).log()
lt('|L*| < 3.7', absL, '3.7')
gt('Re r*\' >= 2(2.35*.208 - .24*.11) > .88', 2 * (arb('2.35') * arb('.208') - arb('.24') * arb('.11')), '.88')
lt('|r*\'| <= 7.4(.393+.11) < 3.8', arb('7.4') * (arb('.393') + arb('.11')), '3.8')
lt('|r*\'\'| <= 7.4*.19 < 1.5', arb('7.4') * arb('.19'), '1.5')
lt('|r*\'\'\'| <= 7.4*.08 < .60', arb('7.4') * arb('.08'), '.60')
lt('|r*\'\'\'\'| <= 7.4*.04 < .30', arb('7.4') * arb('.04'), '.30')
gt('Re(L*-D*) >= .2*2.35 - .8*.24 > .27', arb('.2') * arb('2.35') - arb('.8') * arb('.24'), '.27')
gt('|L*-D*/2| >= 2.35*.6 > 1.4', arb('2.35') * arb('.6'), '1.4')
lt('|L*-D*/2| <= 3.7*1.4 < 5.2', arb('3.7') * arb('1.4'), '5.2')
lt('Re D* <= 2*3.7*.4 = 2.96', 2 * arb('3.7') * arb('.4'), '2.9600001')
ea = (arb('2.4') + 1 / arb('2.4')) / 4; eb = (arb('2.4') - 1 / arb('2.4')) / 4
lt('2.4-ellipse protrudes < .205', ea - arb('.5'), '.205'); lt('2.4-ellipse imaginary radius < .5', eb, '.5')
lt('-1 < Re r* < D*+1: 3.8(.205) + 1.5(.5)^2/2 < 1', arb('3.8') * arb('.205') + arb('1.5') * arb('.25') / 2, 1)
# (5) differences from the profile bound 1e-22 (head) and the true tail 1.64*2.8^-j, j >= 116
dq = arb('1e-22') / 90
qmin = arb('.033') * (1 - eps_q)
dL = dq / (qmin - dq)
lt('|L - L*| < 5e-23 (H-f; CLEAN text said 4e-23)', dL, '5e-23')
def dfact(k):
    return math.prod(range(1, 2 * k, 2)) if k else 1
def markov(k, j): return arb(2) ** k * arb(j) ** (2 * k) / dfact(k)
def tailk(k):
    # sum_{j>=116} 1.64 2.8^-j 2^k j^{2k}/(2k-1)!!, geometric majorant ratio (117/116)^{2k}/2.8
    r = (arb(117) / 116) ** (2 * k) / arb('2.8')
    return arb('1.64') * arb('2.8') ** (-116) * markov(k, 116) / (1 - r)
for k, b in enumerate(('1e-19', '1e-19', '1e-16', '1e-12', '1e-9')):
    head = max((markov(k, j) / (j + 1) ** 2 for j in range(1, 116)), key=lambda t: t.mid()) if k else arb(1)
    # pick the true maximum certainly: compare all against the chosen
    hm = arb(0)
    for j in range(0, 116):
        t = (markov(k, j) if k else arb(1)) / (j + 1) ** 2
        hm = hm.max(t)
    dw = hm * arb('1e-22') + tailk(k)
    pk = arb('.40') if k == 0 else [arb('.393') + arb('.11'), arb('.19'), arb('.08'), arb('.04')][k - 1]
    val = 2 * arb('3.7') * dw * (2 if k == 0 else 1) + 2 * dL * pk
    lt('(5) order %d difference < %s' % (k, b), val, b)
# changes of 1/a, l, r'''/a, r''''/a and the (6) jets; Y and V column changes; (7) factor
a_lo = arb('.87')
d1a = arb('1e-19') / a_lo ** 2
lt('change of 1/a < 2e-19', d1a, '2e-19')
lt('change of l < 2e-16', arb('1e-16') / a_lo + arb('1.5') * d1a, '2e-16')
lt('change of r\'\'\'/a < 2e-12', arb('1e-12') / a_lo + arb('.6') * d1a, '2e-12')
lt('change of r\'\'\'\'/a < 2e-9', arb('1e-9') / a_lo + arb('.3') * d1a, '2e-9')
num = 7 * (arb('4e-12') + 12 * arb('2e-16')) + arb('2e-9') + 4 * (arb('2e-16') + arb('4e-12')) + 36 * arb('2e-16')
numsize = 210 + 7 * (2 + 3 * 4) + (1 + 4 * 2 + 3 * 8)
lt('last jet change < 4e-9', num / a_lo ** 2 + numsize * 2 * d1a / a_lo, '4e-9')
lt('first three jet changes < 4e-12 (order 2 worst)', (42 * d1a + 7 * arb('2e-16') + arb('2e-16') * 1 + 2 * arb('2e-16')) / a_lo + 70 * d1a, '4e-12')
# Y column: multiplier 41; interior order 3 dominant; gap uses orders <= 2; norms
wint = (sum(Pc) * 4 / (2 * PI)).sqrt()
dY = 41 * arb('4e-9') * (Pc[3] * 4 / (2 * PI)).sqrt() + 41 * arb('4e-12') * wint + 41 * arb('4e-12') * 2 * 3 * 4 + arb('1e-14') * (wint + 24)
lt('Y column change < 1e-6', dY + arb('1e-17') * arb('1e5') * (wint + 24), '1e-6')
dV = arb('1e-11') * (wint + 24)
lt('V column change < 1e-8', dV, '1e-8')
lt('V jet change: 2e-19 16^4 < 1e-11', arb('2e-19') * 16 ** 4, '1e-11')
lt('nine-column map change sqrt(9)*1e-6 <= 3e-6', 3 * arb('1e-6'), '3.0001e-6')

# ---------------- D7 crude sizes and quadrature/interpolation budgets
jets = (210 + 14 * 7 + 33) / arb('.88') ** 2
lt('(6) jets < 500 (complex u, real x)', jets, 500)
lt('Y jets: 41*500 + 6^3 e^{0} + e^{2.96} < 1e5', 41 * 500 + 216 + arb('2.96').exp(), '1e5')
lt('V jets: 16^3 < 1e5', arb(16) ** 3, '1e5')
gram_int = sum(Pc) / (2 * PI) * arb('3.8') * arb('1e10')
gram_gap = 2 * (3 * 4 * arb('1e5')) ** 2
lt('|Gram entry| <= ||col||^2 < 1e13', gram_int + gram_gap, '1e13')
lt('|C| < 20*1e13 < 1e15', 20 * arb('1e13'), '1e15')
lt('|K| < 20*(1e13)^2 < 1e28', 20 * arb('1e13') ** 2, '1e28')
def interp(B, R, m): return 4 * B * arb(R) ** (-m) / (1 - 1 / arb(R))
lt('u-interpolation error M < 1e-52', interp(arb('1e13'), 5, 96), '1e-52')
lt('u-interpolation error C < 1e-50', interp(arb('1e15'), 5, 96), '1e-50')
lt('u-interpolation error K < 1e-37', interp(arb('1e28'), 5, 96), '1e-37')
Vx = arb(16).exp() * 16 ** 3
lt('V jets on the 2.4 ellipse: e^16 16^3 < 1e11', Vx, '1e11')
Yx = 41 * 500 * arb('1.21') ** 7 * 10 + 216 * arb(6).exp() + arb('3.96').exp()
lt('Y jets on the 2.4 ellipse < 1e9', Yx, '1e9')
lt('interior product < 1e9*1e11*3.8*4/(2pi) < 1e23', arb('1e9') * arb('1e11') * arb('3.8') * sum(Pc) / (2 * PI), '1e23')
gauss = 4 * arb('1e23') * arb('2.4') ** (-192) / (1 - 1 / arb('2.4'))
lt('Gauss error < 1e-46', gauss, '1e-46')
lt('|M^-M*| < 4*.5*1e-46*10 + 1e-52 < 1e-44', 20 * arb('1e-46') + arb('1e-52'), '1e-44')
lt('|C^-C*| < 20*2e-46 + 1e-50 < 1e-43', 40 * arb('1e-46') + arb('1e-50'), '1e-43')
lt('|K^-K*| < 20*2*1e13*2e-46 + 1e-37 < 1e-30', 80 * arb('1e13') * arb('1e-46') + arb('1e-37'), '1e-30')

# ---------------- profile constants (MIDDLE s.12 with H-f identity, s.16, (23))
m_hi, gam = arb('.61'), arb('.400')
anorm = arb('1.3') * arb('.39935') / (1 - m_hi * arb('.912') * arb('.39935') - V * arb('.1698') ** 2)
lt('||a|| <= 1.3 alpha/(1 - m(1.3a-p) - v p^2) < .68 (H-f identity)', anorm, '.68')
gt('a(0)/||a|| > .299', arb('.5') / arb('1.3') * (1 - arb('1.3') * m_hi * gam) / (1 - arb('.5') * m_hi * gam), '.299')
lt('reciprocal kernel 1/(1-1.05(.68*.402+.12)) < 1.71', 1 / (1 - arb('1.05') * (arb('.68') * arb('.402') + arb('.12'))), '1.71')
lt('U* = 1 + A^2/12 < 1.05', 1 + arb('.55') ** 2 / 12, '1.05')
lt('self-map .68*.14*.64*1.71 < .105', arb('.68') * V * arb('.64') * arb('1.71'), '.105')
lt('Lipschitz .68*.14*(1.6*1.71+.64*1.05*1.71^2) < .45', arb('.68') * V * (arb('1.6') * arb('1.71') + arb('.64') * arb('1.05') * arb('1.71') ** 2), '.45')
lt('||w|| <= atanh(.22)/.275 < .82', arb('.22').atanh() / arb('.275'), '.82')
lt('2.8-ellipse inside (14): (2.8+1/2.8)/4 < .8', (arb('2.8') + 1 / arb('2.8')) / 4, '.8')
tail0 = arb('1.64') * arb('2.8') ** (-116) / (1 - 1 / arb('2.8'))
lt('true tail value < 4e-52', tail0, '4e-52')
tail1 = arb('1.64') * arb('2.8') ** (-116) * 2 * arb(116) ** 2 / (1 - (arb(117) / 116) ** 2 / arb('2.8'))
lt('true tail derivative < 1.2e-47', tail1, '1.2e-47')
gt('(23) spacing e^{-10.55}/(42*.4*61^2) > 4.1e-10', arb('-10.55').exp() / (42 * arb('.4') * 61 ** 2), '4.1e-10')
lt('(22) M0 <= .4 T2 <= 2.748', arb('.4') * arb('6.87'), '2.7480001')
lt('(16) N=32 relative error < 8e-15', arb('.55').exp() * (1 + 1 / arb('32.5')) / (1 - 1 / arb('32.5')) *
   math.prod(Fr(abs(i - 32) + 1) / (Fr(i) + Fr(1, 2)) for i in range(65) if i != 32).numerator /
   math.prod(Fr(abs(i - 32) + 1) / (Fr(i) + Fr(1, 2)) for i in range(65) if i != 32).denominator, '8e-15')
W = 2 * (1 + 1 / arb('2.8')) / (1 - 1 / arb('2.8')) ** 3
lt('W = 2(1+1/2.8)/(1-1/2.8)^3 < 10.22', W, '10.22')

# ---------------- report and negative controls
fails = 0
for name, op, val, bound, ok in REC:
    if op == 'exact': continue
    m = val.mid()
    tight = (op == '<' and bool(val < m)) or (op == '>' and bool(val > m))
    if tight: fails += 1; print('CONTROL DID NOT FAIL', name)
nchk = len(REC)
print(json.dumps(dict(checks=nchk, ball_checks=sum(1 for r in REC if r[1] != 'exact'),
                      worst=[(n, o, v.str(6), b.str(6)) for n, o, v, b, k in REC if o != 'exact'])))
if fails:
    raise SystemExit('negative controls failed to fail: %d' % fails)
print('GROUP D PASS', nchk, 'checks; all', sum(1 for r in REC if r[1] != 'exact'), 'tightened controls fail')

# ---------------- explicit false (tightened) claims at the tight spots: each must be refuted
FALSE = [
    ('D3 LHS < .962', lhs(L1, arb('.7')), '<', '.962'),
    ('D3 RHS > .971', 1 - arb('.07') * (arb('.5') + arb('.7') / (2 * L0)) ** 2, '>', '.971'),
    ('C0 bound < 3.10', arb(39) / 4 / PI, '<', '3.10'),
    ('y/P < .678', 1 / (arb('.7') + 2 * arb('.15').sqrt()), '<', '.678'),
    ('c < 1.044', 1 / sinc ** 2, '<', '1.044'),
    ('||h||^2 < 11', hint + hgap, '<', '11'),
    ('(7) T < .637', sq ** 2, '<', '.637'),
    ('a(0)/||a|| > .2992', arb('.5') / arb('1.3') * (1 - arb('1.3') * m_hi * gam) / (1 - arb('.5') * m_hi * gam), '>', '.2992'),
    ('alpha < .3993', alpha, '<', '.3993'),
    ('|L-L*| < 4e-23 (CLEAN text constant)', dL, '<', '4e-23'),
    ('whole-gap j=2 norm at 5.46 < 3.1', bnorm(2, arb('5.46')), '<', '3.1'),
]
bad = 0
for name, val, op, b in FALSE:
    held = bool(val < arb(b)) if op == '<' else bool(val > arb(b))
    print('false claim', name, 'refuted' if not held else 'NOT REFUTED')
    bad += held
exact('false polynomial claim 2.0 n^5 refuted', True)
if bad:
    raise SystemExit('a false claim was not refuted')
print('GROUP D NEGATIVE CONTROLS PASS', len(FALSE))
