/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit true

public section

namespace TauCeti

open Filter MeasureTheory Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} {f : ℝ → E}
  {a : ℝ}

/-- As `sigma` decreases to `1`, the one-sided Laplace transform
`∫ u in Ici a, exp (-u (sigma - 1)) • f u` of a function integrable on the half-line `u ≥ a`
converges to its undamped integral. -/
theorem tendsto_setIntegral_exp_smul (hf : IntegrableOn f (Ici a) μ) :
    Tendsto (fun sigma : ℝ ↦ ∫ u in Ici a, Real.exp (-u * (sigma - 1)) • f u ∂μ)
      (𝓝[≥] 1) (𝓝 (∫ u in Ici a, f u ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ Real.exp (max 0 (-a)) * ‖f u‖)
    (.of_forall fun sigma ↦ (Continuous.aestronglyMeasurable (by fun_prop)).smul hf.1) ?_
    (hf.norm.const_mul _) (.of_forall fun u ↦ ?_)
  · filter_upwards [Icc_mem_nhdsGE (by norm_num : (1 : ℝ) < 2)] with sigma ⟨h1, h2⟩
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u (hu : a ≤ u)
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    gcongr
    rcases le_total 0 u with h | h <;> nlinarith [le_max_left 0 (-a), le_max_right 0 (-a)]
  · have hexp : Tendsto (fun sigma : ℝ ↦ Real.exp (-u * (sigma - 1))) (𝓝 1) (𝓝 1) :=
      (by fun_prop : Continuous fun sigma : ℝ ↦ Real.exp (-u * (sigma - 1))).tendsto' 1 1 (by simp)
    simpa using (hexp.mono_left nhdsWithin_le_nhds).smul_const (f u)



end TauCeti
