module

public import CatalanCore.Uniform.Decay.Machine.Gas.Log.Basic
public import CatalanCore.Carried.WeakLaplacian.Analysis.InnerProductSpace.Laplacian.Basic
public import CatalanCore.Carried.WeakLaplacian.Analysis.InnerProductSpace.Laplacian.Integral

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine
open MeasureTheory
open scoped Laplacian ContDiff

 theorem gasLog_poly_integrable (p : Polynomial ℂ) (ψ : ℂ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z => Real.log ‖p.eval z‖ * Δ ψ z) := by
  simpa only [smul_eq_mul] using (gasLog_poly_local p).integrable_smul_right_of_hasCompactSupport
    (hψ.of_le (by simp)).continuous_laplacian (hc.of_isClosed_subset (isClosed_tsupport _) (TauCeti.tsupport_laplacian_subset ψ))

 theorem logPolynomial_integral (p : Polynomial ℂ) (hp : p ≠ 0) (ψ : ℂ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ z, Real.log ‖p.eval z‖ * Δ ψ z =
      2 * Real.pi * ∑ a ∈ p.roots.toFinset, (p.roots.count a : ℝ) * ψ a := by
  classical
  have hd : Continuous (Δ ψ) := (hψ.of_le (by simp)).continuous_laplacian
  have hi : Integrable (Δ ψ) := hd.integrable_of_hasCompactSupport (hc.of_isClosed_subset (isClosed_tsupport _) (TauCeti.tsupport_laplacian_subset ψ))
  have hlog (a : ℂ) : Integrable (fun z => Real.log ‖z - a‖ * Δ ψ z) := by
    have hi := gasLog_poly_integrable (Polynomial.X - Polynomial.C a) ψ hψ hc
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hi
    exact hi
  have hs (a : ℂ) : Integrable (fun z => (p.roots.count a : ℝ) *
      (Real.log ‖z - a‖ * Δ ψ z)) := (hlog a).const_mul _
  have he : (fun z => Real.log ‖p.eval z‖ * Δ ψ z) =ᵐ[volume]
      (fun z => Real.log ‖p.leadingCoeff‖ * Δ ψ z +
        ∑ a ∈ p.roots.toFinset, (p.roots.count a : ℝ) * (Real.log ‖z - a‖ * Δ ψ z)) := by
    filter_upwards [gasLog_poly_ae p hp] with z hz
    rw [hz, add_mul, Finset.sum_mul]
    simp only [mul_assoc]
  rw [integral_congr_ae he, integral_add (hi.const_mul _) (integrable_finsetSum _ fun a _ => hs a),
    integral_const_mul, TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport
      (hψ.of_le (by simp)) hc, mul_zero, zero_add,
    integral_finsetSum _ (fun a _ => hs a)]
  simp_rw [integral_const_mul, logKernel_integral _ ψ hψ hc]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

end CatalanCore.Uniform.Decay.Machine
#print axioms CatalanCore.Uniform.Decay.Machine.logPolynomial_integral
