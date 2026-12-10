module

public import CatalanCore.Uniform.Decay.Machine.EP
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import CatalanCore.Uniform.Decay.Machine.Gas.Log.Basic
public import CatalanCore.Uniform.Decay.Machine.Gas.Log.Rational

@[expose] public section

set_option linter.style.longLine false

/-! # The Laplacian of `log |f - a|`, for a rational function `f` -/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory
open scoped Laplacian ContDiff

/-- `Δ log |z - a| = 2π δ_a`. -/
theorem integral_log_mul_laplacian (a : ℂ) (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ z, Real.log ‖z - a‖ * Δ ψ z = 2 * Real.pi * ψ a := by
  exact logKernel_integral a ψ hψ hc

/-- `Δ log |f - a| = 2π (δ at the points f sends to a, minus δ at the poles)`, for all `a` off a finite set. -/
theorem RatFun.integral_log_mul_laplacian (f : RatFun) : ∃ E : Finset ℂ, ∀ a ∉ E, ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ z, Real.log ‖f.evalC z - a‖ * Δ ψ z =
      2 * Real.pi * ((∑ᶠ z ∈ {z | f.denomC.eval z ≠ 0 ∧ f.evalC z = a}, ψ z) - ∑ q ∈ f.poles, (f.mult q : ℝ) * ψ q) := by
  exact ratFun_logKernel_integral f

/-- The logarithmic growth of `f` is locally integrable. -/
theorem RatFun.locallyIntegrable_log (f : RatFun) (B : ℝ) (hB : 0 ≤ B) : LocallyIntegrable fun z => Real.log (1 + ‖f.evalC z‖ + B) := by
  exact ratFun_logGrowth_local f B hB

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.integral_log_mul_laplacian
#print axioms CatalanCore.Uniform.Decay.Machine.RatFun.integral_log_mul_laplacian
#print axioms CatalanCore.Uniform.Decay.Machine.RatFun.locallyIntegrable_log
