# Ancillary files

Scripts and saved outputs for the two computations of the paper
"The Feigenbaum fixed point at the ends of its parameters".
They are deposited with the paper, and they are available in the folder
`paper-two-ends/anc` of
https://github.com/slitsey/catalan-irrationality-measure.

The paper has one computer-assisted step in a proof: the exact rational
evaluation of two fractions in the proof of Lemma 4.7 (the determinant of
the two limiting modes), which is part of the proof of Theorem 4
(differential independence of delta and alpha near order one). It uses no
floating-point or interval arithmetic. The second script gives numerical
values of the first-order coefficients q_1 and delta_1 of Theorem 6, stated
in Remark 5.7 as numerical values; no proof uses them.

## Requirements

- Python 3 (run here with Python 3.13.2).
- `det_rational.py` uses only the Python standard library (`fractions`).
- `first_order_values.py` needs python-flint (run here with python-flint
  0.9.0); it uses Arb balls only as high-precision floating-point numbers
  (midpoints), so it certifies nothing.

If python-flint is not installed, set the environment variable `ANC_PYLIBS`
to a folder that holds it; the script then puts that folder first on its
import path. No script reads or writes any file; each prints to standard
output.

## Running

Run from this folder, for example

    python -I det_rational.py > det_rational.out

and compare with the saved `.out` file. Output is deterministic: the saved
`.out` files are the outputs of these commands (apart from the elapsed times
printed by `first_order_values.py`). `det_rational.py` stops with an
`AssertionError` if any fraction differs from the integers displayed in the
paper or if any inequality fails, so an output ending in `PASS` means that
all checks passed. Running times are wall times on an Intel Core Ultra 7
155H under Windows 11.

## Contents

| paper location | script | what it does | arithmetic | command | output | time |
|---|---|---|---|---|---|---|
| Lemma 4.7 (proof), Section 4 | `det_rational.py` | forms the moments m_0, ..., m_19 of the limiting law by (4.8) in increasing order, the coefficients a_j = (-1)^floor(j/2) b_j / j! (j = 0, ..., 19), and evaluates P_1(11/7) and P_{-1}(33/7) by Horner's rule (s_19 = a_19, s_j = s_{j+1} v + a_j, P = v s_0); asserts that the reduced fractions are the displayed n_+/d_+ and n_-/d_-, that P_1(11/7) > 2 and P_{-1}(33/7) - P_1(11/7) > 1, and the bounds 30 * 5^20/20! < 1/500 and 31 * 3/1260 + 1/500 < 1/12 | exact rational | `python -I det_rational.py` | `det_rational.out` (ends `PASS`) | < 1 s |
| Remark 5.7 (after Theorem 6), equation (5.10) | `first_order_values.py` | continues the doubling fixed point from d = 2 (checked against Feigenbaum's alpha and delta to 25 digits) to the thirteen orders d = 400/j, j = 4, ..., 16, by Chebyshev collocation and Newton's method in the signed-root form; at each order prints q_d and delta(d) (dominant eigenvalue of a collocation of T, power iteration) with the changes from M = 100 to 130 and from degree N to 1.25N + 4 (at most 3e-40 in q_d and 2e-37 in delta(d)); then extrapolates polynomially in 1/d for degrees K = 6, ..., 12; at K = 12: q = 0.0333810597573, q_1 = 0.52196142, delta_inf = 29.57630029, delta_1 = -470.38889, with successive differences shrinking by about 0.4 per degree; the paper states q = 0.03338106, q_1 = 0.521961, delta_inf = 29.57630, delta_1 = -470.39 | 512-bit floating point (python-flint midpoints) | `python -I first_order_values.py` | `first_order_values.out` | 75 s |

## Notes

- The equation and lemma numbers above are those of the paper's current
  version.
- In `first_order_values.py` the check at d = 2 against Feigenbaum's
  constants (alpha = -2.502907875095892822283902873218...,
  delta = 4.669201609102990671853203820466...) is asserted to 25 digits.
