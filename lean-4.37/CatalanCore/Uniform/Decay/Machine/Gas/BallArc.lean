module

public import CatalanCore.Uniform.Decay.Machine.Gas.BallArc.Density
public import CatalanCore.Uniform.Decay.Machine.Gas.BallArc.Tails

@[expose] public section

/-! # Ball majorants and contour tails from their geometry

The inverse Hölder arc estimate is `BallArcAux.arc_ballMajA`.
`real_density_ballMajA` covers bounded real densities. The operations `finset_sum`,
`enlarge`, `dominated`, `smul`, and `smaller_exponent` combine them without designs.
`Curve.tails_of_pieces` proves the exact regularity field from finite-length bounded
pieces and vertical rays with linear growth in absolute imaginary height.
`Curve.ofCharge_tails` discharges measurability automatically for charge-defined curves.

The arc lemma works on any measurable parameter set I, not only a closed interval:
AEMeasurable γ on volume.restrict I, a bound ‖γ t‖≤b with b>0 on I, and
|s-t|≤C*‖γ s-γ t‖^α on I, α>0, give coefficient max C 0 * 2^α.
No restriction on endpoint values or interval convention is needed. The source
volume is bounded directly by its diameter. This proves the requested 0<α≤1 case.

The density lemma accepts f:ℝ→ℝ≥0∞ bounded a.e. by ofReal M on Icc a d,
M≥0, and gives b=1+|a|+|d|, A=2M, α=1. Domination and scalar multiplication
allow any smaller measure. Finite sums use common b,α; enlarge supplies common
support radii/coefficient bounds. smaller_exponent replaces α by 0<β≤α and
uses A+A*b^α, the extra term controlling radii at least one by the total mass.

PieceGeometry has exactly the requested two geometric alternatives: finite
arclength and bounded coordinates with u bounded below, or a vertical-line
parameter x+it on J with u≥c|t|-A, c>0. A half-line J gives either vertical ray;
absolute height includes its reflection, as required by C8. No bank parameter is
used. tails_of_pieces assumes identity maps and empty species bank lists and
Measurable u, as authorized in C9. It returns the exact Regular.tails field with
θ=1. ofCharge_tails removes the measurability hypothesis for u=Φ-ℓ via the proved
ofCharge_measurable and the existing EPMeas theorems. These statements have no design. -/

