# Ancillary files

Scripts and saved outputs for the computer-assisted parts of the paper
"The poles of the resolvent of the Feigenbaum linearization". They are
available in the folder `paper-resolvent/anc` of
https://github.com/slitsey/catalan-irrationality-measure.

All Node scripts use only the standard library. `low5.js` and `cones5.js` are
self-contained (the integer arithmetic they need is copied into each), and
`prop_numbers.py` is self-contained as well. `certify.js` is not read by any
script. They were run with Node.js v24.22.1. `compare4_audit2.py` uses only the Python standard library (`fractions`).
`monotone_m.py` needs numpy.

## Run order

Run from this folder.

    node low5.js                  # compare with low5.out
    node cones5.js                # compare with cones5.out
    node geo4.js                  # compare with geo4.out
    python prop_numbers.py            # compare with prop_numbers.out
    python compare4_audit2.py     # compare with compare4_audit2.out
    python monotone_m.py          # compare with monotone_m.out (needs numpy)

Output is deterministic, and the saved `.out` files are the outputs of these
commands. `low5.js` writes `w4.json` and `cones5.js` writes `tmp120.json`.
`geo4.js` reads both, so run those two first. Each script stops with an
exception if any inequality fails.

## Contents

| file | what it checks | paper section |
|---|---|---|
| `certify.js` | the original arithmetic library of the computation (enclosed polynomial for the fixed point, integer series, interval-style bounds). Kept for reference. No script reads it: the parts that `low5.js` and `cones5.js` use are copied into them | Section 6 |
| `prop_numbers.py`, `prop_numbers.out` | the constants a, Q, psi, beta, f(Q), S(1), computed from the enclosed polynomial with exact rational interval arithmetic, and compared with the brackets of Proposition 2.1 | Section 2 |
| `low5.js`, `low5.out` | enclosure of the fixed point (radius 1e-15), local inverse of the branch and the local solution, shifted inverses, bordered systems for the coordinate modes 1 and Q^2, and for the negative eigenvalues m=2 and m=4 | Section 9 |
| `cones5.js`, `cones5.out` | the fixed ten-row inverse and the two majorants for the rows 6 to 15 | Section 6 |
| `geo4.js`, `geo4.out` | geometry of the contour, slit envelope of the local solution (this also gives -.12 < W_*(0) < -.105, at the center j=0 of the slit grid), circle weights and moments at m=16 | Sections 7 and 9 |
| `compare4_audit2.py`, `compare4_audit2.out` | exact rational verification of the kernel sums, the matrices M and M_real, the readout row and the supersolutions | Section 7 |
| `monotone_m.py`, `monotone_m.out` | floating-point check (needs numpy) that the matrix entries of the weighted estimate stay below the listed ones for m = 16 to 399, 500, 800, 1200. Extra check of the monotonicity argument, not used in a proof | Section 7 |

## `cones5.js`: what the paper cites and where it is printed

`cones5.js` is a standalone script in the same sense as `low5.js`: it copies the
arithmetic it needs (BigInt polynomial balls at scale 10^94, 120 retained
coefficients), has no regular-expression patching, no `.replace` and no `eval`,
and does not read `certify.js`. Its output is byte for byte the saved
`cones5.out`, and the file `tmp120.json` that it writes is byte for byte the
saved one. (`toFixed` splits a decimal string on its exponent; that is input
parsing only.)

The lines of `cones5.out` are numbered from 1: line 1 is `norms` (the
unweighted l1 norms of h, rho, u, 1/u, the residual of u^2 = h, and the
residual of P_f(h) = y); line 2 is `upper`; line 3 is `lower`; line 4 is
`PASS fixed inverse`. The six numbers on lines 2 and 3 are the six columns of
the table of Section 6 (the second and sixth are lower bounds, the other four
upper bounds). Silent checks are `limit(...)` calls in the code that stop the
script with an exception if they fail.

| paper (Section 6, su:ca1) | inequality cited | `cones5.out` line, or the check in `cones5.js` |
|---|---|---|
| the data | h, rho, u are Newton proposals checked by residual: P_f(h) - y below 1e-35 (weighted norm), and below 1e-50 in l1 | line 1, last entry 4.9e-93; silent checks `inverse residual`, `weighted` |
| same | weighted norms (sum of \|c_j\|(7/4)^j): \|h\| < 2.5, \|h-1\| < 2, \|1+.7 rho\| < .6 | silent, `weighted` |
| same | u is the half-reciprocal square root: reciprocal norm below 27, residual of u^2 = h below 1e-50 | line 1: 1/u norm 15.26, residual 6.7e-93; silent `root` |
| same | slope bound (norm of rho below 1.63) and second derivative of P_f below 3 at 1.53 | silent, `slope`, `curvature` |
| same | the scale q is within 1e-8 of -.39953528 (used for the readout row) | silent, `scale` |
| the matrix | \|u\| < 1.24 on the unit disk. This is derived in the paper from the mixture representation and the checked norm of h, not checked in the code; the code uses 1.24 as the base of the error vector `A` | `A` in the code (`ceil(A[i-1]*124n,100n)`); the related check sum(u) < 1.65 is silent, `root` |
| the retained block | the first ten pivots 1 + (H_n)_nn are nonzero | silent, `pivot m`, m = 0,...,9 |
| the majorants | the cone checks x + A u < u and x + A w < w, for the upper block (rows 10 to 15) and the lower block (rows 6 to 9) | silent, `cone` |
| table, upper block | \|chi\|u < 1.94 | line 2, entry 1 = 1.9241 |
| same | min chi_i > 2.06 | line 2, entry 2 = 2.0608 |
| same | max \|H_ii\| < .004 | line 2, entry 3 = .003429 |
| same | max (\|H\|u)_i < .011 | line 2, entry 4 = .009988 |
| same | max i^2 (\|H\|w)_i < .373 | line 2, entry 5 = .3721 |
| same | min -i^2 Phi_i > .605 | line 2, entry 6 = .6059 |
| table, lower block | \|chi\|u < 2.31 | line 3, entry 1 = 2.3081 |
| same | min chi_i > 2.91 | line 3, entry 2 = 2.9183 |
| same | max \|H_ii\| < .003 | line 3, entry 3 = .002586 |
| same | max (\|H\|u)_i < .033 | line 3, entry 4 = .03219 |
| same | max i^2 (\|H\|w)_i < .644 | line 3, entry 5 = .6429 |
| same | min -i^2 Phi_i > .657 | line 3, entry 6 = .6576 |
| overall | all of the above passed | line 4, `PASS fixed inverse` |

The comparison of each of the twelve numbers with its threshold is the final
`limit(bounds.every(...),"block bounds")` of the code, which is silent.

`low5.js` also prints a shifted-inverse value for the shift 15. The paper does
not use it.

## `low5.js`: what the paper cites and where it is printed

`low5.js` is a standalone script. It copies the arithmetic it needs (BigInt
polynomial balls at scale 10^94, with a floating-point matrix inverse used only
to propose an approximate inverse, which is then checked with integers). It
has no regular-expression patching and no `eval`, and it does not read
`certify.js`. Its output is byte for byte the saved `low5.out`, and the file
`w4.json` that it writes is byte for byte the saved one, so no formatting
differs.

The lines of `low5.out` are numbered below from 1. Comparisons marked
"silent" are `limit(...)` checks in the code that stop the script with an
exception if they fail. They print nothing. The paper section is the one that
quotes the inequality.

| paper (Section 9) | inequality cited | `low5.out` line, or the check in `low5.js` |
|---|---|---|
| fixed-point enclosure, Prop. 9.1, part (1) | normalized norms of the two inner arguments less than .497 and .699 | line 1, `xA` = .49690, `xS` = .69836 (the check that both are below 1 is silent, in `fixedPoint`) |
| same, part (1) | on the ball of radius .001, \|F(1)\| > .398, the outer numerator has norm below 3, and \|D^2 R\| < 1.3e8 | silent, in `fixedPoint` (`composition domains`, `Newton bounds`); the Cauchy factor 1.3e8 is the constant in `lip`, printed as `lip` = 2.678e-7 on line 1 |
| same, part (2) | derivative of the Newton update below 4e-7, as the sum 1.5e-8 + 2.8e-9 + 2.7e-7 | line 1: `low` = 1.4755e-8, `high` = 2.836e-9, `lip` = 2.678e-7; the comparison with 4e-7 is silent |
| same, part (2) | displacement below 2.62e-24 on the ball of radius 1e-15 | line 1: `defect` = 2.618e-24, `radius` = 1e-15; the comparison is silent |
| same, parts (4) and (5) | the real interval for q = F(1) is (-.4, -.399), and G(q) > .7 | silent, in `fixedPoint` (`real scaling interval`, `disjoint restrictive intervals`) |
| Section 9, local inverse | displacement below 8e-16 | line 2: `defect` = 7.885e-16 |
| same | derivative norm below .601 | line 2: `contraction` = .60069 |
| same | norm of (U - .56)/.33 below .882 | line 2: `ux` = .88175 |
| same | enclosure radius 1e-13 | line 2: `radius` |
| local solution W | inverse of I + K on the first 60 rows has norm below 4; printed 3.07 | line 3: `inner_inverse_norm` = 3.0672 (the defect allowance .0016 and the bound 4 are silent) |
| same | solution error below 1.7e-11 | silent, in `verifyW` (`W solution error`); the polynomial is written to `w4.json` |
| shifted inverses L_h, h0 = 5 | L_h at most 1.62 | line 4: 1.61799 |
| same, h0 = 10 | L_h at most 1.22 | line 5: 1.21546 |
| same, h0 = 16 | L_h at most 1.06 | line 7: 1.05018 |
| (not used) | shift 15 | line 6: 1.06407 |
| bordered system, j = 0 (6 rows, disk .65, 1.45) | \|I - L B\| at most .696, below .9 | line 8: `high` = .69595 (the comparison with .9 is silent) |
| same | inverse norm 2.78 | line 8: `inverse_norm` = 2.7768 |
| same | amplitude center .32336, error 4.7e-4, and the scalar s excludes zero | line 8: `amplitude_center` = .32336, `amplitude_error` = 4.713e-4, `coefficient` = -.89535, `error` = 1.305e-3 (`c < -error` is silent) |
| bordered system, j = 2 (16 rows) | \|I - L B\| at most .664 | line 9: `high` = .66445 |
| same | inverse norm 33.8 | line 9: `inverse_norm` = 33.779 |
| same | amplitude center -.0016503, error 2.6e-9, negative | line 9: `amplitude_center` = -.00165026, `amplitude_error` = 2.596e-9 (the sign check is silent) |
| negative eigenvalue m = 2 (19 rows, half-width 1e-12) | \|I - L B\| at most .020, below .95 | line 10: `defect` = .020025 (the comparison with .95 is silent) |
| same | s changes sign across the interval: -3.114e-10 and 3.114e-10, error 2.70e-10 | line 10: `left`, `right`, `endpointError` |
| same | the scalar for the right side (f', 0) is -.5435, error below 4e-9 | line 10: `force` = -.54354, `error` = 3.094e-9 |
| negative eigenvalue m = 4 (20 rows) | \|I - L B\| at most .014 | line 11: `defect` = .013851 |
| same | s changes sign: -4.768e-10 and 4.769e-10, error 2.47e-10 | line 11: `left`, `right`, `endpointError` |
| same | the scalar for (f', 0) is -.5747, error below 4e-9 | line 11: `force` = -.57466, `error` = 2.778e-9 |
| Table 1, m = 2, 4 | the centers -0.123652712552687 and -0.0573070210666818 and half-width 1e-12 | the array `guess` and `halfWidth` in `verifyNegativeModes`; they are inputs and are not printed |

Not printed by any script: the numbers of Proposition 2.1 (the bounds on a, Q,
psi, beta and f(Q)), which the paper reads as evaluations of the polynomial
enclosed by line 1.
