/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import CatalanCore.Carried.WeakLaplacian.Data.ENNReal.Inv
import CatalanCore.Carried.WeakLaplacian.MeasureTheory.Function.Lp.Exponent
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Restriction and set integration on finite-measure sets

This file provides the continuous map from `Lᵖ` to `L¹` obtained by restricting to a
finite-measure set, together with the corresponding set-integral map.  These constructions are
useful whenever an `Lᵖ` identity is tested against integrals on finite-measure sets. It also
collects facts about restricting `Lᵖ` classes and their representatives to measurable or
finite-measure sets.

## Main declarations

* `TauCeti.tendsto_setLIntegral_enorm_sub_of_tendsto_Lp`: convergence of representatives on a
  finite-measure set.
* `MeasureTheory.MemLp.coeFn_toLp_indicator_restrict`: recover a function from its zero extension
  on a measurable subset.

* `Set.LpToL1RestrictCLM`: restriction from `Lᵖ` to `L¹` on a finite-measure set.
* `Set.LpToL1RestrictCLM_coeFn`: the restricted class has the original representative almost
  everywhere.
* `Set.setIntegralLp`: integration on a finite-measure set as a continuous linear map on
  `Lᵖ`.
* `Set.setIntegralLp_apply`: the pointwise formula for this map.
* `MeasureTheory.Lp.integralPositiveLinearMap`: integration against a finite measure as a
  positive linear functional on real `Lᵖ`.
* `TauCeti.totallyBounded_restrict_of_forall_eqOn`: restricting a totally bounded family of `Lᵖ`
  classes to a measurable set on which they agree with given functions.
* `TauCeti.tendsto_setLIntegral_enorm_sub_of_tendsto_Lp`: convergence of representatives on a
  finite-measure set.
* `TauCeti.setIntegral_norm_le_toReal_eLpNorm_restrict`: on a set of measure at most one, the
  integral of the norm is at most the `Lᵖ` norm.
* `MeasureTheory.MemLp.coeFn_toLp_indicator_restrict`: recover a function from its zero extension
  on a measurable subset.
* `MeasureTheory.Lp.toReal_eLpNorm_restrict_mono`: the `Lᵖ` seminorm of an element of `Lᵖ(Ω)` on
  subsets of `Ω` is monotone in the subset.
* `MeasureTheory.Lp.toReal_eLpNorm_restrict_le_norm`: the `Lᵖ` seminorm of an element of `Lᵖ(Ω)`
  on a subset of `Ω` is at most its norm.
* `MeasureTheory.Lp.isClosed_setOf_ae_notMem_imp_eq_zero`: the `Lᵖ` classes vanishing off a set
  form a closed set.
* `MeasureTheory.LpToLpRestrictCLM_eq_zero_iff`: the restriction of an `Lᵖ` class to a set vanishes
  exactly when the class vanishes almost everywhere on that set.
* `MeasureTheory.MemLp.integrableOn_of_subset` and
  `MeasureTheory.MemLp.integrableOn_norm_sub_sq_of_subset`: a function in `Lᵖ(t)`, `1 ≤ p`, is
  integrable on every subset of `t` of finite measure, and for `p = 2` so is its squared distance
  to any constant.
* `MeasureTheory.MemLp.setIntegral_norm_sq_le_eLpNorm_sq_mul_measureReal_rpow`: Hölder's
  inequality bounding the integral of `‖g‖²` over a subset `s ⊆ t` of finite measure by
  `‖g‖²_{L^q(t)} μ(s)^{1 - 2/q}`, `2 ≤ q`.
-/

public section

noncomputable section

namespace Set

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ENNReal

variable {E F 𝕜 : Type*} [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
  {μ : Measure E} {p : ENNReal} [Fact (1 ≤ p)]

/-- Restrict an `Lᵖ` class to a finite-measure set and view it as an `L¹` class. -/
def LpToL1RestrictCLM (s : Set E) (hμs : μ s < ∞) :
    Lp F p μ →L[𝕜] Lp F 1 (μ.restrict s) := by
  letI : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  exact (Lp.ofExponentLEL (ν := μ.restrict s) 𝕜 F (Fact.out : 1 ≤ p)).comp
    (LpToLpRestrictCLM E F 𝕜 μ p s)

/-- The restricted `L¹` class agrees almost everywhere with the original `Lᵖ` class. -/
theorem LpToL1RestrictCLM_coeFn (s : Set E) (hμs : μ s < ∞)
    (f : Lp F p μ) :
    LpToL1RestrictCLM (𝕜 := 𝕜) s hμs f =ᵐ[μ.restrict s] f := by
  let _ : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  rw [LpToL1RestrictCLM, ContinuousLinearMap.comp_apply, Lp.coeFn_ofExponentLEL]
  exact LpToLpRestrictCLM_coeFn 𝕜 s f

variable [NormedSpace ℝ F] [SMulCommClass ℝ 𝕜 F] [CompleteSpace F]

/-- Integrate an `Lᵖ` class over a finite-measure set as a continuous linear map. -/
def setIntegralLp (s : Set E) (hμs : μ s < ∞) :
    Lp F p μ →L[𝕜] F :=
  (L1.integralCLM' 𝕜 (α := E) (E := F) (μ := μ.restrict s)).comp
    (LpToL1RestrictCLM (𝕜 := 𝕜) s hμs)

/-- The set integral of an `Lᵖ` class agrees with the integral of its representative. -/
@[simp]
theorem setIntegralLp_apply (s : Set E) (hμs : μ s < ∞)
    (f : Lp F p μ) :
    setIntegralLp (𝕜 := 𝕜) s hμs f = ∫ x in s, f x ∂μ := by
  rw [setIntegralLp, ContinuousLinearMap.comp_apply, ← L1.integral_eq' 𝕜,
    L1.integral_eq_integral]
  exact integral_congr_ae (LpToL1RestrictCLM_coeFn s hμs f)

end Set

namespace MeasureTheory.Lp

open scoped ENNReal

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ] (p : ℝ≥0∞)
  [Fact (1 ≤ p)]

variable {μ p}

end MeasureTheory.Lp

namespace TauCeti

open Filter _root_.MeasureTheory Set
open scoped ENNReal Topology

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
  {μ : Measure α} {p : ℝ≥0∞}

end TauCeti

namespace MeasureTheory

section Subset

open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s t : Set X}

end Subset

end MeasureTheory
