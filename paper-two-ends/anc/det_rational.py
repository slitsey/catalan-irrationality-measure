"""Lemma on the determinant of the two limiting modes: exact rational evaluations.

Exact rational arithmetic (Python's fractions module only).

1. Forms the moments m_0, ..., m_19 of the limiting law of Y from
       m_0 = 1,  m_j = (sum_{i<j} binom(j,i) m_i) / (2^j (2 - (-1)^j) - 1),
   computed in the order j = 1, 2, ..., 19.
2. Forms the coefficients, for j = 0, ..., 19,
       c_j = (-1)^floor(j/2) b_j / j!,
       b_j = sigma (2 m_j + m_{j+1})      (j even),
       b_j = 3 * 2^j m_j / (2^(j+1) - 1)  (j odd).
3. Evaluates P_sigma(v) = v * (c_0 + c_1 v + ... + c_19 v^19) at
   v = 11/7 (sigma = 1) and v = 33/7 (sigma = -1) by Horner's rule:
       s = c_19;  s = s*v + c_j for j = 18, 17, ..., 0;  P = v*s.
4. Prints numerators and denominators in lowest terms, asserts that they are
   the integers displayed in the paper, and asserts
       P_1(11/7) > 2  and  P_{-1}(33/7) - P_1(11/7) > 1.
   Also asserts the tail bound 30 * 5^20 / 20! < 1/500 and the bound
   31 * 3/1260 + 1/500 < 1/12 used in the proof.

Prints PASS at the end.
Run:  python -I det_rational.py
"""
import sys
sys.dont_write_bytecode = True
from fractions import Fraction as R
from math import comb, factorial

DEG = 19

# step 1: moments of Y, in the order j = 1, ..., 19 (b_18 uses m_19, the last one)
m = [R(1)]
for j in range(1, DEG + 1):
    m.append(sum(comb(j, i) * m[i] for i in range(j)) / (2 ** j * (2 - (-1) ** j) - 1))

def coeffs(sigma):
    c = []
    for j in range(DEG + 1):
        if j % 2 == 0:
            b = sigma * (2 * m[j] + m[j + 1])
        else:
            b = R(3 * 2 ** j) * m[j] / (2 ** (j + 1) - 1)
        c.append((-1) ** (j // 2) * b / factorial(j))
    return c

def horner_P(sigma, v):
    c = coeffs(sigma)
    s = c[DEG]
    for j in range(DEG - 1, -1, -1):
        s = s * v + c[j]
    return v * s

Pplus = horner_P(1, R(11, 7))
Pminus = horner_P(-1, R(33, 7))

N_PLUS = int("1161079015828161072882243047619743742380"
             "3633129352997083050097677814749942091509")
D_PLUS = int("4681021619566608601961990383366870535868"
             "293642882571594422610742700160000000000")
N_MINUS = int("7857358691874995978294717159966649204178"
              "189546452770170694729126584459122603")
D_MINUS = int("2140384828334068862351161583615395764000"
              "134267436018104445638199680000000000")

print("moments m_1..m_5 :", ", ".join(str(x) for x in m[1:6]))
print("P_1(11/7)  numerator  :", Pplus.numerator)
print("P_1(11/7)  denominator:", Pplus.denominator)
print("P_1(11/7)  ~ %.6f" % float(Pplus))
print("P_-1(33/7) numerator  :", Pminus.numerator)
print("P_-1(33/7) denominator:", Pminus.denominator)
print("P_-1(33/7) ~ %.6f" % float(Pminus))

assert (Pplus.numerator, Pplus.denominator) == (N_PLUS, D_PLUS)
assert (Pminus.numerator, Pminus.denominator) == (N_MINUS, D_MINUS)
print("fractions equal the integers displayed in the paper")

assert Pplus > 2
assert Pminus - Pplus > 1
print("P_1(11/7) > 2 and P_-1(33/7) - P_1(11/7) > 1")

assert R(30 * 5 ** 20, factorial(20)) < R(1, 500)
assert 31 * R(3, 1260) + R(1, 500) < R(1, 12)
print("tail bound 30*5^20/20! < 1/500 and 31*3/1260 + 1/500 < 1/12")
print("PASS")
