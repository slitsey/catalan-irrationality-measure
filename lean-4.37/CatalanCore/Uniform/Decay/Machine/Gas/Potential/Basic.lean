module

public import CatalanCore.Uniform.Decay.Machine.EP
public import CatalanCore.Uniform.Decay.Machine.TrialBall
public import CatalanCore.Carried.WeakLaplacian.Analysis.InnerProductSpace.Laplacian.Basic

@[expose] public section

set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Filter Topology CatalanCore.Decay.ComplexEnergy
open scoped Laplacian ContDiff

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {b A α : ℝ}

namespace PotentialAux

theorem potential_bound (h : BallMajA μ b A α) (t : ℂ) :
    ‖potC μ t‖ ≤ μ.real Set.univ * Real.log (1 + ‖t‖ + b) + A / α := by
  exact (norm_integral_le_integral_norm _).trans (by simpa only [Real.norm_eq_abs] using integral_abs_log_le h t)

theorem measurable_rational (f : RatFun) : Measurable f.evalC := by
  have he : f.evalC = fun z => f.numC.eval z / f.denomC.eval z := funext f.evalC_eq
  rw [he]
  exact (Polynomial.continuous _).measurable.div (Polynomial.continuous _).measurable

theorem potential_majorant_local (h : BallMajA μ b A α) {g : ℂ → ℂ}
    (hg : LocallyIntegrable fun z => Real.log (1 + ‖g z‖ + b)) :
    LocallyIntegrable fun z => μ.real Set.univ * Real.log (1 + ‖g z‖ + b) + A / α := by
  convert (hg.smul (μ.real Set.univ)).add (locallyIntegrable_const (A / α)) using 1

theorem potential_local (h : BallMajA μ b A α) {g : ℂ → ℂ} (hm : Measurable g)
    (hg : LocallyIntegrable fun z => Real.log (1 + ‖g z‖ + b)) :
    LocallyIntegrable fun z => potC μ (g z) := by
  apply (potential_majorant_local h hg).mono ((BallMajA.continuous_potC h).measurable.comp hm).aestronglyMeasurable
  exact ae_of_all _ fun z => (potential_bound h (g z)).trans (le_abs_self _)

theorem log_kernel_integrable (h : BallMajA μ b A α) {g : ℂ → ℂ} (hm : Measurable g)
    (hg : LocallyIntegrable fun z => Real.log (1 + ‖g z‖ + b))
    {v : ℂ → ℝ} (hv : Continuous v) (hc : HasCompactSupport v) :
    Integrable (fun p : ℂ × ℂ => Real.log ‖g p.1 - p.2‖ * v p.1) (volume.prod μ) := by
  have hmeas : Measurable (fun p : ℂ × ℂ => Real.log ‖g p.1 - p.2‖ * v p.1) :=
    (Real.measurable_log.comp ((hm.comp measurable_fst).sub measurable_snd).norm).mul
      (hv.measurable.comp measurable_fst)
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun z => (integrable_log_norm_sub h (g z)).mul_const (v z), ?_⟩
  have hi : Integrable (fun z => (μ.real Set.univ * Real.log (1 + ‖g z‖ + b) + A / α) * ‖v z‖) := by
    simpa only [smul_eq_mul] using (potential_majorant_local h hg).integrable_smul_right_of_hasCompactSupport hv.norm hc.norm
  refine hi.mono' (hmeas.aestronglyMeasurable.norm.integral_prod_right') ?_
  refine ae_of_all _ fun z => ?_
  simp_rw [norm_mul, Real.norm_eq_abs]
  rw [integral_mul_const, abs_of_nonneg (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (abs_nonneg _))]
  exact mul_le_mul_of_nonneg_right (integral_abs_log_le h (g z)) (abs_nonneg _)

theorem potential_swap (h : BallMajA μ b A α) {g : ℂ → ℂ} (hm : Measurable g)
    (hg : LocallyIntegrable fun z => Real.log (1 + ‖g z‖ + b))
    {v : ℂ → ℝ} (hv : Continuous v) (hc : HasCompactSupport v) :
    ∫ z, potC μ (g z) * v z = ∫ a, (∫ z, Real.log ‖g z - a‖ * v z) ∂μ := by
  simp_rw [potC, ← integral_mul_const]
  exact integral_integral_swap (log_kernel_integrable h hm hg hv hc)

theorem laplacian_compact {ψ : ℂ → ℝ} (hc : HasCompactSupport ψ) : HasCompactSupport (Δ ψ) :=
  hc.of_isClosed_subset (isClosed_tsupport _) (TauCeti.tsupport_laplacian_subset ψ)

theorem locallyIntegrable_potential (hb : 0 < b) (hA : 0 ≤ A) (hα : 0 < α) (h : BallMajA μ b A α) : LocallyIntegrable (potC μ) := by
  exact (BallMajA.continuous_potC h).locallyIntegrable

theorem rational_continuousAt_potential (f : RatFun) (hb : 0 < b) (hA : 0 ≤ A) (hα : 0 < α) (h : BallMajA μ b A α) {z : ℂ} (hz : z ∉ f.poles) :
    ContinuousAt (fun z => potC μ (f.evalC z)) z := by
  have hd : f.denomC.eval z ≠ 0 := by simpa only [f.mem_poles_iff, Polynomial.IsRoot] using hz
  have he : ContinuousAt f.evalC z := by
    rw [show f.evalC = (fun w => f.numC.eval w / f.denomC.eval w) from funext f.evalC_eq]
    exact (Polynomial.continuous _).continuousAt.div (Polynomial.continuous _).continuousAt hd
  exact (BallMajA.continuous_potC h).continuousAt.comp he


end PotentialAux

end CatalanCore.Uniform.Decay.Machine
