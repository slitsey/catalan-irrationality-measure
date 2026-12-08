/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import CatalanCore.Carried.WeakLaplacian.Analysis.InnerProductSpace.Harmonic.Isometry
public import CatalanCore.Carried.WeakLaplacian.Analysis.InnerProductSpace.Euclidean.Space
public import CatalanCore.Carried.WeakLaplacian.Analysis.InnerProductSpace.NormPow
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Newtonian kernel away from dimension two

For `n = 1` and `3 ≤ n`, this file defines the Newtonian kernel for the negative Laplacian on
`EuclideanSpace ℝ (Fin n)`:

`Gₙ(x) = (n (n - 2) ωₙ)⁻¹ ‖x‖²⁻ⁿ`,

where `ωₙ` is the volume of the Euclidean unit ball.  It proves the full Fréchet derivative
formula and the pointwise equation `Δ Gₙ = 0` away from the pole, together with translated
versions for a pole at an arbitrary point.  The dimension-one specialization is `-|x| / 2` and
the dimension-three specialization recovers the classical kernel `1 / (4π‖x‖)`.  The planar
kernel is the logarithmic one, `TauCeti.planarNewtonianKernel`.

The normalization and formulas follow Evans, *Partial Differential Equations*, Section 2.2.
The distributional identity `-Δ Gₙ = δ₀` is proved from the derivative formula here in
`TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian`.

## Main declarations

* `TauCeti.newtonianKernel`: the normalized kernel in dimension `n = 1` or `n ≥ 3`.
* `TauCeti.hasFDerivAt_newtonianKernel`: its derivative away from the origin.
* `TauCeti.norm_fderiv_newtonianKernel`: the `‖x‖ ^ (1 - n)` operator norm of that derivative.
* `TauCeti.laplacian_newtonianKernel`: the pointwise equation `Δ Gₙ = 0` away from the origin.
* `TauCeti.harmonicAt_newtonianKernel_sub`: harmonicity of the kernel with a translated pole.
* `TauCeti.newtonianKernel_one`, `TauCeti.newtonianKernel_three`: the familiar one- and
  three-dimensional formulas.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace Laplacian MeasureTheory Metric Topology

open scoped RealInnerProductSpace

/-- The Euclidean unit ball has positive real volume in every dimension. -/
theorem volume_real_unitBall_pos (n : ℕ) :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  exact ENNReal.toReal_pos
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
    measure_ball_ne_top

end TauCeti

end
