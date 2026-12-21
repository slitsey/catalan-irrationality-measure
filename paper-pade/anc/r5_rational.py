"""Theorem 5 (Subsection 3.7 of the paper): exact rational recheck of the period
polynomial, the five Rouche disks, the two sheets, the gap and the angular
margin, with finite contact checks on a sample drifting fraction.

Run: python -I r5_rational.py > r5_rational.out
"""
from math import comb
import os
import sys

_libs = os.environ.get("ANC_PYLIBS")
if _libs:
    sys.path.insert(0, _libs)
from flint import fmpq as Q


class K:
    """a + b sqrt(3) + i(c + d sqrt(3)), with rational coordinates."""
    def __init__(self, a=0, b=0, c=0, d=0):
        self.v = tuple(map(Q, (a, b, c, d)))

    def __add__(self, y):
        return K(*(a+b for a, b in zip(self.v, y.v)))

    def __neg__(self):
        return K(*(-a for a in self.v))

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        a, b, c, d = self.v
        e, f, g, h = y.v
        return K(a*e+3*b*f-c*g-3*d*h, a*f+b*e-c*h-d*g,
                 a*g+3*b*h+c*e+3*d*f, a*h+b*g+c*f+d*e)

    def __pow__(self, n):
        result = K(1)
        for _ in range(n):
            result = result*self
        return result

    def __eq__(self, y):
        return self.v == y.v

    def __repr__(self):
        return str(self.v)

    def bounds(self):
        a, b, c, d = self.v
        return [(min(x+y*lo, x+y*hi), max(x+y*lo, x+y*hi))
                for x, y in ((a, b), (c, d))]

    def upper(self):
        return sum(max(abs(x), abs(y)) for x, y in self.bounds())

    def lower(self):
        return max(max(x, -y, Q(0)) for x, y in self.bounds())


lo, hi = Q(1732050807, 10**9), Q(1732050808, 10**9)
assert lo**2 < 3 < hi**2
zero, one = K(), K(1)
w = K(0, Q(1, 2), Q(1, 2))
assert w**12 == one and w**6 == -one and w**4 != one


def add(f, g):
    n = max(len(f), len(g))
    p = [x+y for x, y in zip(f+[zero]*(n-len(f)), g+[zero]*(n-len(g)))]
    while p and p[-1] == zero:
        p.pop()
    return p


def times(f, g):
    p = []
    for i, x in enumerate(f):
        p = add(p, [zero]*i + [x*y for y in g])
    return p


def column(a, c, coeffs):
    for x in reversed(coeffs):
        a, c = add(a, [zero]+[x*y for y in c]), a
    return a, c


def taylor(f, z, j):
    return sum((K(comb(k, j))*f[k]*z**(k-j) for k in range(j, len(f))), zero)


def majorant(f, r, j):
    return sum(comb(k, j)*f[k].upper()*r**(k-j) for k in range(j, len(f)))


centres = [(-222129, -459697), (37479, 509174), (756430, 286771),
           (511702, -626566), (1465555, -392694)]
xs = [w**j for j in range(1, 13)]
A, C = column([one], [], xs)
B, D = column([], [one], xs)
assert add(A, D) == [one]
assert add(times(A, D), [-x for x in times(B, C)]) == [zero]*12+[-one]
assert A == [one, -one, K(1, 1), K(-3, -2), K(5, 3), K(-4, -2), one]
assert [K(2)*v for v in C] == [
    K(2), K(-2, -1, -1), K(3, 3, 3, 1), K(-6, -4, -6, -4),
    K(5, 3, 9, 5), K(-2, 0, -4, -2)]
assert majorant(C, Q(8, 5), 2) < 500 and majorant(A, 1, 1) < 110
assert majorant(A, 1, 0) < 31 and majorant(C, 1, 0) < 50
assert 31**2+32**2+50**2+144**2 < 200**2
assert C[-1].lower() > 3
delta = Q(1, 1000)
assert 2*delta - Q(1, 10**5) - 500*delta**2 > Q(1, 1000)
for j, (a, b) in enumerate(centres):
    x, y = Q(a, 10**6), Q(b, 10**6)
    z = K(x, 0, y)
    assert taylor(C, z, 0).upper() < Q(1, 10**5)
    margins = [(2, 1), (4, 2), (2, 1), (1, 1), (4, 3)][j]
    for endpoints, bound in zip(taylor(C, z, 0).bounds(), margins):
        assert max(map(abs, endpoints))*10**6 < bound
    dr = taylor(C, z, 1).bounds()
    component, sign, bound = [(0, 1, 6), (0, 1, 5), (1, 1, 2),
                              (1, -1, 3), (0, -1, 10)][j]
    assert min(sign*u for u in dr[component]) > bound
    left, right = taylor(A, z, 0).bounds()[0]
    if j in (0, 3):
        assert right < Q(1, 20)
    if j in (1, 2):
        assert left > Q(19, 20)
    lower, upper = [(500, 520), (800, 810), (1510, 1530)][j//2]
    assert ((lower+1)*delta)**2 < x*x+y*y < ((upper-1)*delta)**2
    for c, d in centres[:j]:
        assert (a-c)**2+(b-d)**2 > 2000**2
    print("disk", j+1, "PASS", ["other", "dominant", "dominant", "other", "outside"][j])
assert 39*288 < 508*755
assert 3*Q(33, 100)**2*Q(4, 100)**2*Q(66, 100) > Q(3, 10000)

# Uniform bounds in the argument moving the angle.
r, eps, h = Q(17, 20), Q(1, 10**12), Q(1, 10**6)
assert r**12 < Q(143, 1000) and 1-4*r**12 > Q(64, 100)**2
assert 610*6 < 4000 and 610*78*7*eps < Q(34, 100)*h
assert 4000*12*7*eps/Q(64, 100) < Q(6, 10)*h
assert Q(82, 100)-200*2*Q(16, 10)*h-Q(34, 100)*h > Q(8, 10)
assert Q(143, 1000)/Q(8, 10)**2 < Q(1, 4)
assert Q(16, 10)/4+Q(34, 100)/Q(8, 10) < 1
assert Q(3, 10000)/202 > h
print("PASS period polynomial, five Rouche disks, two sheets, gap and angular margin")

# q + 1/q = 6/5 is not an algebraic integer, so q has infinite order.
# The factors (j+i)/(j-i) give a divergent sum of angles and tend to 1.
q = K(Q(3, 5), 0, Q(4, 5))
drift, phase = [], one
for j in range(1, 28):
    phase = phase*K(Q(j*j-1, j*j+1), 0, Q(2*j, j*j+1))
    drift.append(q**j*phase)

# Test contact on actual pairs, including the reverse row convention.
tested = 0
for base, mod in ((w, one), (w, K(1, 0, Q(3, 5))),
                  (q, one), (q, K(1, 0, Q(3, 5))), (None, one)):
    coeffs = drift if base is None else [
        base**j*(mod if j == 2 else one) for j in range(1, 28)]
    for m in range(2, 27, 2):
        a, b = column([one], [one], coeffs[:m])
        u, v = column([one], [one], coeffs[:m+1])
        lead = one
        for x in coeffs[1:m:2]:
            lead = lead*x
        assert len(a) <= m//2+1 and len(b) == m//2+1 and b[-1] == lead
        det = one
        for x in coeffs[:m+1]:
            det = det*x
        assert add(times(u, b), [-x for x in times(v, a)]) == [zero]*(m+1)+[det]
        # (l1+l2)/l1 for the first row of the full product is the reversed fraction.
        l1, _ = column([one], [], coeffs[:m])
        ra, rb = column([one], [one], coeffs[:m][::-1])
        assert (a, l1) == (ra, rb)
        tested += 1
print("PASS", tested, "finite contact, leading coefficient and reversal checks")
