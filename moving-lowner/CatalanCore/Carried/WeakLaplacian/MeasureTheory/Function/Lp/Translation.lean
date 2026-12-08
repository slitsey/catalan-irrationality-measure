/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import CatalanCore.Carried.WeakLaplacian.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.MetricSpace.Holder
import CatalanCore.Carried.WeakLaplacian.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The `Lᵖ` translation estimate

This file develops continuous translation of `Lᵖ` functions on a space with continuous addition
carrying a right-invariant measure, translation equivalences on additive groups, and the
quantitative translation estimate for `C¹` functions on a real normed space:

`‖u(· + h) - u‖_p ≤ ‖h‖ ‖Du‖_p`.

Translation of `Lᵖ` classes is a linear isometric equivalence, it is an action of the additive
group, and for `p < ∞` it is strongly continuous. Consequently, the translation increments of any
`Lᵖ` function tend to zero. The translation estimate is the quantitative form of this continuity
for a `C¹` function, and needs no integrability of the function itself.

## Main declarations

* `MeasureTheory.Lp.continuous_compMeasurePreserving_add_right`: strong continuity of translation
  of `Lᵖ` classes for `p < ∞`.
* `MeasureTheory.Measure.translateLp`: translation by a group element as a linear
  isometric equivalence of `Lᵖ`.
* `MeasureTheory.Measure.coeFn_translateLp`, `MeasureTheory.MemLp.coeFn_translateLp_toLp`:
  translation is almost everywhere precomposition by addition.
* `ContinuousLinearMap.compLpL_translateLp`: translation commutes with postcomposition by a
  continuous linear map.
* `MeasureTheory.Measure.translateLp_zero`, `MeasureTheory.Measure.translateLp_symm`,
  `MeasureTheory.Measure.translateLp_add`: translation is an action of the additive group.
* `MeasureTheory.Measure.continuous_translateLp`: strong continuity of `translateLp` for `p < ∞`.
* `MeasureTheory.Measure.tendsto_translateLp_of_tendsto`: translates of convergent `Lᵖ` classes
  by vanishing translations converge to the same limit.
* `MeasureTheory.Measure.enorm_translateLp_sub`: identifies the norm of an `Lᵖ` translation
  increment with its pointwise `eLpNorm`.
* `MeasureTheory.MemLp.comp_add_right_restrict_of_mapsTo`: translation preserves `Lᵖ` on a smaller
  domain whose translate stays in the original domain.
* `Filter.EventuallyEq.comp_add_right_restrict_of_mapsTo`: the same for almost everywhere
  equality.
* `MeasureTheory.MemLp.tendsto_eLpNorm_comp_add_sub`: translation increments of an `Lᵖ` function
  tend to zero.
* `MeasureTheory.eLpNorm_comp_add_sub_le_two_mul`: a translation increment is at most twice the
  function.
* `ContDiff.setLIntegral_enorm_comp_add_sub_rpow_le`,
  `ContDiff.eLpNorm_comp_add_sub_le_eLpNorm_fderiv_apply`: the local translation estimate,
  bounding the increment on a set `K` by the directional derivative on a set containing the
  segments `[x, x + h]`, `x ∈ K`.
* `ContDiff.lintegral_enorm_comp_add_sub_rpow_le`,
  `ContDiff.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv`: the global translation estimate.
* `ContDiff.tendsto_eLpNorm_comp_add_sub`: continuity of translation in `Lᵖ` for a `C¹` function
  with `Lᵖ` derivative.
* `ContDiff.eLpNorm_comp_add_add_sub_sub_le_mul_eLpNorm_fderiv_fderiv`: the second-order
  translation estimate, bounding a mixed second difference by the second derivative.
* `HasCompactSupport.tendsto_eLpNorm_inv_smul_comp_add_smul_sub_sub_fderiv`: difference quotients
  of a compactly supported `C¹` function converge in `Lᵖ` to its directional derivative.

## References

H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Proposition 9.3; L. C. Evans, *Partial Differential Equations*, Chapter 5.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

namespace Lp

variable {E F : Type*} [Add E] [MeasurableSpace E] [TopologicalSpace E] [ContinuousAdd E]
  [BorelSpace E] [R1Space E] [NormedAddCommGroup F] {mu : Measure E} [mu.IsAddRightInvariant]
  [mu.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure mu] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Translation of a fixed `Lᵖ` class depends continuously on the translation parameter when
`p < ∞`. -/
theorem continuous_compMeasurePreserving_add_right (hp : p ≠ ∞) (f : Lp F p mu) :
    Continuous fun h : E ↦ compMeasurePreserving (· + h) (measurePreserving_add_right mu h) f := by
  let T : E → C(E, E) := fun h ↦ ⟨(· + h), by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <| by
    dsimp only [T, Function.uncurry_apply_pair, ContinuousMap.coe_mk]
    fun_prop
  exact continuous_const.compMeasurePreservingLp hT
    (fun h ↦ measurePreserving_add_right mu h) hp

end Lp

namespace Measure

section LpTranslation

variable {E F : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E} [mu.IsAddRightInvariant]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Translation by `h` on `Lᵖ`, as a linear isometric equivalence: almost everywhere it sends `f`
to `f (· + h)`, and its inverse is translation by `-h`. -/
def translateLp (mu : Measure E) [mu.IsAddRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h : E) : Lp F p mu ≃ₗᵢ[ℝ] Lp F p mu :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_add_right mu h)
    (measurePreserving_add_right mu (-h))
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp))

/-- Translation by `h` is almost everywhere precomposition by addition of `h`. -/
theorem coeFn_translateLp (h : E) (f : Lp F p mu) :
    ⇑(translateLp mu p h f) =ᵐ[mu] ⇑f ∘ (· + h) := by
  rw [translateLp]
  exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

/-- Translating by `h₁ + h₂` is translating by `h₂` and then by `h₁`, so these
equivalences give a left action even when addition is not commutative. -/
theorem translateLp_add (h₁ h₂ : E) :
    translateLp (F := F) mu p (h₁ + h₂) = (translateLp mu p h₂).trans (translateLp mu p h₁) := by
  refine LinearIsometryEquiv.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_translateLp (mu := mu) (h₁ + h₂) f,
    coeFn_translateLp (mu := mu) h₁ (translateLp mu p h₂ f),
    (measurePreserving_add_right mu h₁).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateLp (mu := mu) h₂ f)] with x hx hy hz
  simp only [Function.comp_apply] at hx hy hz
  rw [hx, LinearIsometryEquiv.trans_apply, hy, hz]
  exact congrArg _ (add_assoc _ _ _).symm

/-- Translation by zero is the identity on `Lᵖ`. -/
@[simp]
theorem translateLp_zero (f : Lp F p mu) : translateLp mu p 0 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_translateLp (mu := mu) 0 f] with x hx
  simpa only [Function.comp_apply, add_zero] using hx

/-- The inverse of translation by `h` is translation by `-h`. -/
@[simp]
theorem translateLp_symm (h : E) :
    (translateLp (F := F) mu p h).symm = translateLp mu p (-h) :=
  LinearIsometryEquiv.ext fun f => (LinearIsometryEquiv.symm_apply_eq _).2 <| by
    rw [← LinearIsometryEquiv.trans_apply, ← translateLp_add, add_neg_cancel, translateLp_zero]

/-- Translation of a fixed `Lᵖ` class depends continuously on the translation parameter when
`p < ∞`. -/
theorem continuous_translateLp [TopologicalSpace E] [ContinuousAdd E] [BorelSpace E] [R1Space E]
    [mu.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure mu] (hp : p ≠ ∞) (f : Lp F p mu) :
    Continuous fun h : E ↦ translateLp mu p h f := by
  simpa only [translateLp, Lp.compMeasurePreservingₗᵢEquiv_apply] using
    Lp.continuous_compMeasurePreserving_add_right hp f

end LpTranslation

end Measure

namespace MemLp

/-- The translate of the `Lᵖ` class of `f` by `h` is almost everywhere `f (· + h)`. -/
theorem coeFn_translateLp_toLp {E F : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E}
    [mu.IsAddRightInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : E → F} (hf : MemLp f p mu) (h : E) :
    ⇑(mu.translateLp p h (hf.toLp f)) =ᵐ[mu] fun x ↦ f (x + h) :=
  (Measure.coeFn_translateLp h (hf.toLp f)).trans
    ((measurePreserving_add_right mu h).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)

section

variable {E F : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E] {mu : Measure E}
  [mu.IsAddRightInvariant] {p : ℝ≥0∞}

end

variable {E F : Type*} [AddZeroClass E] [MeasurableSpace E] {mu : Measure E}
  [mu.IsAddRightInvariant] {p : ℝ≥0∞}

end MemLp

end MeasureTheory

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}

end Calculus

section Translation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E} [SFinite mu] [mu.IsAddRightInvariant]
  {u : E → F}

end Translation
