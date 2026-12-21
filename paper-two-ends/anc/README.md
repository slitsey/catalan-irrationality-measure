# Ancillary files

Scripts and saved outputs for the computations of the paper
"The Feigenbaum fixed point at the ends of its parameters".
They are deposited with the paper, and they are available in the folder
`paper-two-ends/anc` of
https://github.com/slitsey/catalan-irrationality-measure.

Six scripts check steps of proofs, and one gives numerical values that no
proof uses.

- `det_rational.py`: the exact rational evaluation of two fractions in the
  proof of Lemma A.2 in Appendix A (the determinant of the two limiting
  modes), part of the proof of Proposition 4.4 and hence of Theorem 4
  (differential independence of delta and alpha near order one).
- `stokes.py`, with the witnesses `center.json` and `inverse-orbit.json`: the
  integer inequalities of Appendix F, Sections F.1-F.3 (the constrained
  limiting return, the two responses and the horn coefficient, summarized
  in the table of Section 8.6), part of the proof of Theorem 22 (the first singularity of the Borel transforms of q, 1/q and
  delta). `orbit.py` regenerates `inverse-orbit.json` from `center.json`.
- `quadratic_bounds.py`: the exact rational comparisons of Appendix C
  (Lemmas C.1 and C.2 and Proposition C.3, used in Theorem 17: uniqueness
  and regularity up to order slightly beyond 2).
- `period_bounds.py`: the exact rational comparisons of Appendix B
  (Lemmas B.1 and B.3, in the proof of Proposition 6.1: lower bounds for the
  radii at small periods).
- `edge_identities.py`: exact polynomial identities used in Lemma D.1 and in
  Propositions B.6-B.8.
- `cel_resonance.py`: exact arithmetic in the number field Q(lambda_sharp)
  in the proof of Proposition 3.6 (continuation around order one): the
  values psi(1), m(N_2) and e(N_11) at the auxiliary resonance are nonzero.
- `first_order_values.py`: numerical values of the first-order coefficients
  q_1 and delta_1 of Theorem 6, stated in Remark 5.7 as numerical values; no
  proof uses them.

No script uses interval arithmetic. The proof scripts use exact integer or
rational arithmetic; floating-point numbers they print serve only for
orientation.

## Requirements

- Python 3 (run here with Python 3.13.2).
- `det_rational.py`, `quadratic_bounds.py`, `period_bounds.py` and
  `cel_resonance.py` use only the Python standard library (`fractions`).
- `stokes.py` and `orbit.py` need python-flint and mpmath (run here with
  python-flint 0.9.0 and mpmath 1.4.1). `edge_identities.py` and
  `first_order_values.py` need python-flint. `first_order_values.py` uses Arb
  balls only as high-precision floating-point numbers (midpoints), so it
  certifies nothing.

If python-flint or mpmath is not installed, set the environment variable
`ANC_PYLIBS` to a folder that holds them; the scripts then put that folder
first on their import path. `stokes.py` reads `center.json` and
`inverse-orbit.json` from the current folder. `orbit.py` overwrites
`inverse-orbit.json`, so run it in a scratch copy. The other scripts read and
write no file; each prints to standard output.

## Running

Run from this folder, for example

    python -I -B stokes.py > stokes.out

and compare with the saved `.out` file. Apart from elapsed times, the output
is deterministic. Each proof script stops with an `AssertionError` if a check
fails, so an output ending in `PASS` means that all checks passed. Running
times are wall times on an Intel Core Ultra 7 155H under Windows 11.

## Contents

| paper location | script | arithmetic | output | time |
|---|---|---|---|---|
| Lemma A.2 (proof), Appendix A | `det_rational.py`: forms the moments m_0, ..., m_19 of the limiting law by (A.2) in increasing order, the coefficients a_j = (-1)^floor(j/2) b_j / j! (j = 0, ..., 19), and evaluates P_1(11/7) and P_{-1}(33/7) by Horner's rule; asserts the displayed fractions n_+/d_+ and n_-/d_-, P_1(11/7) > 2, P_{-1}(33/7) - P_1(11/7) > 1, 30 * 5^20/20! < 1/500 and 31 * 3/1260 + 1/500 < 1/12 | exact rational | `det_rational.out` (ends `PASS`) | < 1 s |
| Appendix F (Sections F.1-F.3), proof of Theorem 22 | `stokes.py`: reads the polynomial witnesses as integer numerators over 2^384 and checks with integers every inequality stated in Sections F.1-F.3 (constants, orbit and derivative bounds, the finite Jacobian and its inverse, the interpolation bounds, the root bounds, the two response vectors, the inverse-orbit tests and the horn-coefficient enclosure) | exact integer | `stokes.out` (ends `PASS all integer inequalities`) | 36 s |
| Appendix C (Lemmas C.1, C.2, Proposition C.3; Theorem 17) | `quadratic_bounds.py` | exact rational | `quadratic_bounds.out` (ends `PASS`) | < 1 s |
| Appendix B (Lemmas B.1, B.3; Proposition 6.1) | `period_bounds.py` | exact rational | `period_bounds.out` (each group `PASS`) | < 1 s |
| Lemma D.1, Propositions B.6-B.8 | `edge_identities.py` | exact polynomial arithmetic | `edge_identities.out` (each group `PASS`) | < 1 s |
| Proposition 3.6 (proof), Section 3.5 | `cel_resonance.py`: checks that P(l) = l^4 + 2l^3 + l^2 - 2l - 1 is irreducible and is the polynomial of lambda_sharp, the triangular action of T on t^j and the eigenvector psi; expands T_{c,0}(gbar + s psi + varsigma) to second order directly from (3.4)-(3.5); evaluates m and e by the moment recurrence; asserts that psi(1), m(N_2) and e(N_11) are nonzero in Q[l]/(P) | exact rational (number field) | `cel_resonance.out` (ends `PASS`) | < 1 s |
| Remark 5.7 (after Theorem 6), equation (5.10) | `first_order_values.py`: continues the doubling fixed point from d = 2 to the thirteen orders d = 400/j, j = 4, ..., 16, by Chebyshev collocation and Newton's method in the signed-root form, and extrapolates polynomially in 1/d; the paper states q = 0.03338106, q_1 = 0.521961, delta_inf = 29.57630, delta_1 = -470.39 | 512-bit floating point (python-flint midpoints) | `first_order_values.out` | 75 s |

## Notes

- The equation, lemma and theorem numbers above are those of the paper's
  current version.
- In `first_order_values.py` the check at d = 2 against Feigenbaum's
  constants (alpha = -2.502907875095892822283902873218...,
  delta = 4.669201609102990671853203820466...) is asserted to 25 digits.
