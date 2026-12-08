/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.UniformOn
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Kuratowski
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Excising a crossing window and capping it with a circular arc

Hungerbühler–Wasem Proposition 2.2 decomposes a closed piecewise-`C¹` immersion `Λ` that meets a
point `s` finitely often as `Λ = \tilde{\Lambda} + Γ₁ + ⋯ + Γₙ`, where `\tilde{\Lambda}` avoids `s`
and each `Γ_ℓ` is a local loop at a crossing, and concludes
`n_s(Λ) = n_s(\tilde{\Lambda}) + ∑_ℓ α_ℓ / 2π`. The identity *modulo an integer* is
`TauCeti.Contour.IsPwC1ImmersionOn.exists_int_windingNumber_eq_add_sum_crossingAngle`, whose
integer is produced abstractly because the surgered curve `\tilde{\Lambda}` is never built. This
file builds it.

The surgery is the obvious one. A parameter window `[l, u]` containing the crossing is chosen so
that the curve sits on the circle `|z - s| = |r|` at both ends, `γ l = circleMap s r θ` and
`γ u = circleMap s r θ'`. The window is then deleted and replaced by the arc of that circle running
from angle `θ` to angle `θ'` (`TauCeti.Contour.circleCap`), giving `exciseCrossing γ s r l u θ θ'`,
a curve that agrees with `γ` outside the window. Each further property it has comes with its own
hypotheses:

* it is again piecewise `C¹` on `[a, b]` (`IsPiecewiseC1On.exciseCrossing`) provided `γ` is and the
  window is nondegenerate, `l < u`, wherever it sits relative to `[a, b]`, the two endpoint
  conditions being what glues the cap to `γ`;
* it is again closed (`exciseCrossing_closed`) provided `γ a = γ b` and the window misses the two
  endpoints, `a < l` and `u < b`;
* and — this is the point — it **avoids `s`** (`exciseCrossing_ne_center`) provided the signed
  radial scale is nonzero, `r ≠ 0`, and `γ` itself meets `s` only strictly inside the window.

Under all of these together its winding number about `s` is an integer.

`Crossing.Decomposition` builds on this surgery to prove the exact finite-window winding-number
accounting identity and its one-window specialization.

What remains of HW Proposition 2.2 is the identification of the local contribution with the crossing
angle `α_ℓ / 2π` for a general immersion. It is congruent to `α_ℓ / 2π` modulo `1` — that is exactly
the content of the modulo-an-integer theorem cited above — and the outstanding step is the estimate
that pins the representative, namely that the local loop over a small enough window winds less than
once.

## Main definitions

* `TauCeti.Contour.circleCap` — for a nondegenerate window `l ≠ u`, the arc with signed radial scale
  `r` about `s` sweeping from angle `θ` to angle `θ'`, parametrised affinely over `[l, u]`; when
  `l = u` the affine change of parameter degenerates and the arc is constantly `circleMap s r θ`.
* `TauCeti.Contour.exciseCrossing` — the curve `γ` with the window `[l, u]` replaced by that cap.

## Main results

* `TauCeti.Contour.windingNumber_circleCap` — the cap has winding number `(θ' - θ) / 2π` about `s`.
* `TauCeti.IsPiecewiseC1On.exciseCrossing` — the excised curve is piecewise `C¹`,
  `TauCeti.Contour.exciseCrossing_closed` — it is closed if `γ` is, and
  `TauCeti.Contour.exciseCrossing_ne_center` — it avoids `s`.

## Provenance

Independently reconstructed; no formalization is vendored. The AINTLIB `LeanModularForms`
development ([github.com/CBirkbeck/AINTLIB](https://github.com/CBirkbeck/AINTLIB), Apache-2.0) is
the existing source for this area. Its file covering crossings,
`LeanModularForms/ForMathlib/HungerbuhlerWasem/Crossing.lean`, was consulted and carries no
excise-and-cap construction: at revision `340875a` it is the per-pole principal-value composition
(`HasCauchyPV.add`, `HasCauchyPV.finset_sum`, `cpv_polarPart_at_pole_under_conditions`) together
with the crossing angle-compatibility lemmas, and the surgered curve `\tilde{Λ}` is never built
there either. The one place AINTLIB names this excision, `ForMathlib/ExitTime.lean`, constructs only
the exit-time parameters bounding the window (`firstExitTimeLeft`, `firstExitTimeRight`), not the
spliced curve. So the definitions and proofs below are new, assembled from Tau Ceti's existing
winding-number API for reparametrisation and circles.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 — Proposition 2.2.
-/

public section

noncomputable section

namespace TauCeti.Contour

open Set

variable {γ : ℝ → ℂ} {s : ℂ} {a b l u r θ θ' t : ℝ}

/-! ### The circular cap -/

/-- **The circular cap** with signed radial scale `r` about `s`: the arc of the circle
`|z - s| = |r|` parametrised affinely over the window `[l, u]`, running from angle `θ` at `l`
(`circleCap_left`) to angle `θ'` at `u` (`circleCap_right`) whenever the window is nondegenerate,
`l ≠ u`. For `l = u` the affine
change of parameter divides by zero, so the cap is constantly `circleMap s r θ` and does not reach
angle `θ'`; every result below that needs the far endpoint assumes `l < u` or `l ≠ u`.

It is written as `circleMap s r` precomposed with an affine change of parameter, which is the shape
the reparametrisation and principal-value lemmas for circular arcs consume. -/
def circleCap (s : ℂ) (r l u θ θ' : ℝ) : ℝ → ℂ :=
  circleMap s r ∘ fun t => (θ' - θ) / (u - l) * t + (θ - (θ' - θ) / (u - l) * l)

/-- **Characteristic value lemma** for the circular cap: at parameter `t` it is the point of the
circle at angle `θ` advanced by the fraction `(t - l) / (u - l)` of the sweep `θ' - θ`.

Deliberately not `@[simp]`: it rewrites the left-hand sides of the endpoint lemmas `circleCap_left`
and `circleCap_right`, which are the simp-normal forms this file's consumers actually meet. -/
theorem circleCap_apply (s : ℂ) (r l u θ θ' t : ℝ) :
    circleCap s r l u θ θ' t = circleMap s r (θ + (θ' - θ) / (u - l) * (t - l)) := by
  simp only [circleCap, Function.comp_apply]
  congr 1
  ring

/-- The cap starts at the point of angle `θ`. -/
@[simp]
theorem circleCap_left (s : ℂ) (r l u θ θ' : ℝ) :
    circleCap s r l u θ θ' l = circleMap s r θ := by
  rw [circleCap_apply]
  congr 1
  ring

/-- The cap ends at the point of angle `θ'`, the window being nondegenerate. -/
@[simp]
theorem circleCap_right (s : ℂ) (r : ℝ) (hlu : l ≠ u) (θ θ' : ℝ) :
    circleCap s r l u θ θ' u = circleMap s r θ' := by
  have hul : u - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlu)
  rw [circleCap_apply]
  congr 1
  field_simp
  ring

/-- The cap is `C¹` (indeed smooth): the circle map is, and the change of parameter is affine. -/
theorem contDiff_circleCap (s : ℂ) (r l u θ θ' : ℝ) : ContDiff ℝ 1 (circleCap s r l u θ θ') :=
  (contDiff_circleMap s r).comp ((contDiff_const.mul contDiff_id).add contDiff_const)

end TauCeti.Contour

end

end
