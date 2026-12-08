module

public import CatalanCore.Uniform.Decay.Machine.Gas.Log
public import CatalanCore.Uniform.Decay.Machine.Gas.Potential.Basic
public import CatalanCore.Carried.WeakLaplacian.Analysis.InnerProductSpace.Laplacian.Basic

@[expose] public section

set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.PotentialAux

open MeasureTheory Filter Topology CatalanCore.Decay.ComplexEnergy
open scoped Laplacian ContDiff

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {b A α : ℝ}

open CatalanCore.Uniform.Decay.Machine

theorem integral_potential_laplacian (hb : 0 < b) (hA : 0 ≤ A) (hα : 0 < α) (h : BallMajA μ b A α) (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : ∫ z, potC μ z * Δ ψ z = 2 * Real.pi * ∫ a, ψ a ∂μ := by
  have hcont : Continuous (fun z : ℂ => 1 + ‖z‖ + b) := by fun_prop
  have hg : LocallyIntegrable (fun z : ℂ => Real.log (1 + ‖z‖ + b)) :=
    (hcont.log fun z => (show 0 < 1 + ‖z‖ + b by positivity).ne').locallyIntegrable
  calc
    _ = ∫ a, (∫ z, Real.log ‖z - a‖ * Δ ψ z) ∂μ := by
      simpa only [id_eq] using potential_swap h measurable_id hg
        (hψ.of_le (by simp)).continuous_laplacian (laplacian_compact hc)
    _ = _ := by
      simp_rw [integral_log_mul_laplacian _ ψ hψ hc]
      exact integral_const_mul _ _

theorem rational_locallyIntegrable_potential (f : RatFun) (hb : 0 < b) (hA : 0 ≤ A) (hα : 0 < α) (h : BallMajA μ b A α) :
    LocallyIntegrable fun z => potC μ (f.evalC z) := by
  exact potential_local h (measurable_rational f) (f.locallyIntegrable_log b hb.le)

theorem rational_integral_potential_laplacian (f : RatFun) (hb : 0 < b) (hA : 0 ≤ A) (hα : 0 < α) (h : BallMajA μ b A α) (ψ : ℂ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ z, potC μ (f.evalC z) * Δ ψ z = 2 * Real.pi *
      ∫ a, ((∑ᶠ z ∈ {z | f.denomC.eval z ≠ 0 ∧ f.evalC z = a}, ψ z) - ∑ q ∈ f.poles, (f.mult q : ℝ) * ψ q) ∂μ := by
  classical
  obtain ⟨E, hE⟩ := f.integral_log_mul_laplacian
  letI : NullSingletonClass μ := ⟨h.singleton_zero⟩
  have hnull : μ (E : Set ℂ) = 0 := E.measure_zero μ
  have hae : ∀ᵐ a ∂μ, a ∉ E := measure_eq_zero_iff_ae_notMem.mp hnull
  rw [potential_swap h (measurable_rational f) (f.locallyIntegrable_log b hb.le)
    (hψ.of_le (by simp)).continuous_laplacian (laplacian_compact hc), ← integral_const_mul]
  exact integral_congr_ae (hae.mono fun a ha => hE a ha ψ hψ hc)

end CatalanCore.Uniform.Decay.Machine.PotentialAux
