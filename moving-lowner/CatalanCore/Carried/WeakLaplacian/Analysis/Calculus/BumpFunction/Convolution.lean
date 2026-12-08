/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Topology.MetricSpace.Lipschitz
public import CatalanCore.Carried.WeakLaplacian.Analysis.Calculus.ContDiff.Convolution

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convolution
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CatalanCore.Carried.WeakLaplacian.Topology.MetricSpace.Holder
import Mathlib.Algebra.Group.EvenFunction
import CatalanCore.Carried.WeakLaplacian.MeasureTheory.Integral.Bochner.Basic

/-!
# Uniform approximation by normalized bumps

Convolution with normalized smooth bumps whose radii tend to zero converges uniformly to
any uniformly continuous Banach-valued function, and uniformly on a set `s` to a function that is
uniformly continuous on a neighbourhood of `s`. For uniformly continuous functions, this
upgrades the pointwise convergence of Mathlib's
`ContDiffBump.convolution_tendsto_right_of_continuous` to uniform convergence, and allows
simultaneous approximation of the derivatives of a compactly supported smooth function.
Normalized-bump convolution also preserves an almost-everywhere bound on a function
(`ContDiffBump.norm_normed_convolution_le`) and its Lipschitz constant, since it averages the
differences of translates (`ContDiffBump.dist_normed_convolution_le_of_dist_sub_le`).
For `K`-Lipschitz data, the pointwise approximation error is at most `K * ρ.rOut`
(`LipschitzWith.dist_normed_convolution_le`).
The convolution at a point only reads the function on the ball of radius `ρ.rOut` around it
(`ContDiffBump.normed_convolution_eq_of_eqOn`), so it commutes with every available derivative
of a `C^N` function, with no support or growth condition
(`ContDiffBump.iteratedFDeriv_normed_convolution`).

Integrals against the mollifications of a uniformly continuous function converge, along any filter
of bump indices with radii tending to zero, to the integral against the function
(`ContDiffBump.tendsto_integral_normed_convolution_smul`).

Along an arbitrary filter of bump indices, convolution with normalized bumps also converges
uniformly on a neighbourhood filter of a point of continuity of the function.

The file also bounds the topological support of `ρ.normed μ ⋆ g` by the Minkowski sum
`closedBall 0 ρ.rOut + tsupport g`, and provides the standard shrinking sequence of bumps
`ContDiffBump.shrinking`, of radii `R / (n + 1)` and `R / (2 * (n + 1))`. These bumps are all
rescalings of the first one (`ContDiffBump.shrinking_apply_eq`), so integrals against their
normalized forms reduce to one kernel (`ContDiffBump.integral_shrinking_normed_mul`).
Integrating a function `H` on a product `X × G` against these bumps in the second variable
tends to the integral of `H (·, 0)` when `H` is continuous near `X × {0}` and vanishes for the
first variable outside a compact set (`ContDiffBump.tendsto_integral_shrinking_normed_smul`).

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open ContinuousLinearMap MeasureTheory Filter Metric
open scoped Convolution Topology Pointwise NNReal ContDiff

namespace ContDiffBump

section Shrinking

variable {X : Type*} {c : X} {R : ℝ}

/-- The bumps of outer radius `R / (n + 1)` and inner radius half of that. Their radii shrink to
zero while the outer radius stays twice the inner one, as Lebesgue differentiation along
normalized bump convolutions requires. -/
noncomputable def shrinking (hR : 0 < R) (n : ℕ) : ContDiffBump c where
  rIn := R / (2 * (n + 1))
  rOut := R / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_left hR (by positivity) (by linarith)

/-- The inner radius of `ContDiffBump.shrinking`. -/
@[simp]
theorem rIn_shrinking (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rIn = R / (2 * (n + 1)) :=
  (rfl)

/-- The outer radius of `ContDiffBump.shrinking`. -/
@[simp]
theorem rOut_shrinking (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut = R / (n + 1) :=
  (rfl)

/-- The outer radius of `ContDiffBump.shrinking` is at most `R`. -/
theorem rOut_shrinking_le (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut ≤ R := by
  rw [rOut_shrinking]
  exact div_le_self hR.le (by simp)

/-- The outer radius of `ContDiffBump.shrinking` is twice its inner radius. -/
theorem rOut_shrinking_eq_two_mul_rIn (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut = 2 * (shrinking hR n : ContDiffBump c).rIn := by
  simp only [rOut_shrinking, rIn_shrinking]
  field_simp

/-- The radii of `ContDiffBump.shrinking` tend to zero. -/
theorem tendsto_rOut_shrinking (hR : 0 < R) :
    Tendsto (fun n : ℕ => (shrinking hR n : ContDiffBump c).rOut) atTop (𝓝 0) := by
  simp only [rOut_shrinking]
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

end Shrinking

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : G → F}

variable [μ.IsAddHaarMeasure] [CompleteSpace F]

end ContDiffBump

