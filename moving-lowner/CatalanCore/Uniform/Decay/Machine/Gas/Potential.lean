module

public import CatalanCore.Uniform.Decay.Machine.Gas.Log
public import CatalanCore.Uniform.Decay.Machine.Gas.Potential.Integral

@[expose] public section
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine
open MeasureTheory CatalanCore.Decay.ComplexEnergy
open scoped Laplacian ContDiff
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {b A α : ℝ}
theorem locallyIntegrable_potC (hb : 0 < b) (hA : 0 ≤ A) (hα : 0 < α) (h : BallMajA μ b A α) : LocallyIntegrable (potC μ) := by
  exact PotentialAux.locallyIntegrable_potential hb hA hα h
theorem integral_potC_mul_laplacian (hb : 0 < b) (hA : 0 ≤ A) (hα : 0 < α) (h : BallMajA μ b A α) (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : ∫ z, potC μ z * Δ ψ z = 2 * Real.pi * ∫ a, ψ a ∂μ := by
  exact PotentialAux.integral_potential_laplacian hb hA hα h ψ hψ hc
theorem RatFun.continuousAt_potC (f : RatFun) (hb : 0 < b) (hA : 0 ≤ A) (hα : 0 < α) (h : BallMajA μ b A α) {z : ℂ} (hz : z ∉ f.poles) :
    ContinuousAt (fun z => potC μ (f.evalC z)) z := by
  exact PotentialAux.rational_continuousAt_potential f hb hA hα h hz
theorem RatFun.locallyIntegrable_potC (f : RatFun) (hb : 0 < b) (hA : 0 ≤ A) (hα : 0 < α) (h : BallMajA μ b A α) :
    LocallyIntegrable fun z => potC μ (f.evalC z) := by
  exact PotentialAux.rational_locallyIntegrable_potential f hb hA hα h
theorem RatFun.integral_potC_mul_laplacian (f : RatFun) (hb : 0 < b) (hA : 0 ≤ A) (hα : 0 < α) (h : BallMajA μ b A α) (ψ : ℂ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ z, potC μ (f.evalC z) * Δ ψ z = 2 * Real.pi *
      ∫ a, ((∑ᶠ z ∈ {z | f.denomC.eval z ≠ 0 ∧ f.evalC z = a}, ψ z) - ∑ q ∈ f.poles, (f.mult q : ℝ) * ψ q) ∂μ := by
  exact PotentialAux.rational_integral_potential_laplacian f hb hA hα h ψ hψ hc
#print axioms locallyIntegrable_potC
#print axioms integral_potC_mul_laplacian
#print axioms RatFun.continuousAt_potC
#print axioms RatFun.locallyIntegrable_potC
#print axioms RatFun.integral_potC_mul_laplacian
end CatalanCore.Uniform.Decay.Machine
