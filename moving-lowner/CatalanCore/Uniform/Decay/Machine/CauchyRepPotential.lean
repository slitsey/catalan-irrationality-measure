module

public import CatalanCore.Uniform.Decay.Machine.CauchyRepCore
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.OperatorNorm

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# CR (cauchy-4), item (v): the logarithmic potential and `Φ - ℓ = Re F + const` (curve-free)

For a finite measure `μ` carried by a closed set `K` (inside a ball), the log potential
`U(z) = ∫ log ‖z - s‖ dμ(s)` is real differentiable off `K` with derivative `h ↦ Re (h · C[μ](z))`
(differentiation under the integral; the kernel `log ‖w - s‖ = Re Log ((w - s) c) - log ‖c‖` is locally
holomorphic).  Hence `Re F - U` is locally constant wherever `F' = C[μ]`, which is the Cauchy
representation `G = C[μ]` of the physical branch (`LegSystem.cauchy_representation`) integrated once.
The additive constants are fixed by the level and normalisation rows (Trial's business).
-/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Filter Topology Metric Set Complex

/-- The logarithmic potential `∫ log ‖z - s‖ dμ(s)`. -/
noncomputable def logPotential (μ : Measure ℂ) (z : ℂ) : ℝ := ∫ s, Real.log ‖z - s‖ ∂μ

/-- The derivative of the kernel `w ↦ log ‖w - s‖` at `x ≠ s` is `h ↦ Re (h / (x - s))`. -/
theorem hasFDerivAt_log_norm_sub {x s : ℂ} (hxs : x ≠ s) :
    HasFDerivAt (fun w : ℂ => Real.log ‖w - s‖)
      (reCLM.comp (ContinuousLinearMap.mul ℝ ℂ ((x - s)⁻¹))) x := by
  set u : ℂ := x - s with hu
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hxs
  set c : ℂ := (starRingEnd ℂ) u with hc
  have hc0 : c ≠ 0 := by simpa [hc] using hu0
  have hcu : u * c = (Complex.normSq u : ℂ) := by rw [hc, Complex.mul_conj]
  have hslit : (x - s) * c ∈ slitPlane := by
    rw [← hu, hcu, mem_slitPlane_iff]
    left
    simpa using Complex.normSq_pos.mpr hu0
  have hd1 : HasDerivAt (fun w : ℂ => (w - s) * c) c x := by
    simpa using ((hasDerivAt_id x).sub_const s).mul_const c
  have hd2 := hd1.clog hslit
  have hd4 := (reCLM.hasFDerivAt.comp x (hd2.hasFDerivAt.restrictScalars ℝ)).sub_const (Real.log ‖c‖)
  have heq : c / ((x - s) * c) = (x - s)⁻¹ := by
    rw [← hu]; field_simp
  refine (hd4.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [isOpen_ne.mem_nhds hxs] with w hw
    have hw0 : w - s ≠ 0 := sub_ne_zero.mpr hw
    show Real.log ‖w - s‖ = (reCLM ((fun w : ℂ => Complex.log ((w - s) * c)) w)) - Real.log ‖c‖
    simp only [reCLM_apply, Complex.log_re, norm_mul]
    rw [Real.log_mul (norm_ne_zero_iff.mpr hw0) (norm_ne_zero_iff.mpr hc0)]
    ring
  · ext h
    simp [heq, hu]
    ring_nf

/-- The log potential of a finite measure carried by a closed set `K` inside a ball is real differentiable
off `K`, with derivative `h ↦ Re (h · C[μ] z)`. -/
theorem hasFDerivAt_logPotential (μ : Measure ℂ) [IsFiniteMeasure μ] {R : ℝ}
    (hR : ∀ᵐ s ∂μ, ‖s‖ ≤ R) {K : Set ℂ} (hK : ∀ᵐ s ∂μ, s ∈ K) (hKc : IsClosed K) {z : ℂ}
    (hz : z ∉ K) :
    HasFDerivAt (logPotential μ)
      (reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (cauchyTransform μ z))) z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl z hz
  set r : ℝ := ε / 2 with hr
  have hrpos : 0 < r := by positivity
  have hfar : ∀ s ∈ K, ∀ x ∈ ball z r, r ≤ ‖x - s‖ := by
    intro s hs x hx
    have h1 : ε ≤ ‖z - s‖ := by
      by_contra hlt
      rw [not_le] at hlt
      exact hball (show s ∈ ball z ε by simpa [dist_eq_norm, norm_sub_rev] using hlt) hs
    have h2 : ‖z - x‖ < r := by rw [norm_sub_rev]; simpa [dist_eq_norm] using hx
    have : ‖z - s‖ ≤ ‖z - x‖ + ‖x - s‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub z x s
      exact this
    linarith
  set M : ℝ := ‖z‖ + R + 1 with hM
  have hFmeas : ∀ x : ℂ, AEStronglyMeasurable (fun s => Real.log ‖x - s‖) μ := fun x =>
    (Real.measurable_log.comp (measurable_norm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hFint : Integrable (fun s => Real.log ‖z - s‖) μ := by
    refine Integrable.of_bound (hFmeas z) (|Real.log r| + |Real.log M|) ?_
    filter_upwards [hR, hK] with s hs hsK
    have h1 : r ≤ ‖z - s‖ := hfar s hsK z (mem_ball_self hrpos)
    have h2 : ‖z - s‖ ≤ M := by
      have := norm_sub_le z s
      rw [hM]; linarith
    have h3 : Real.log r ≤ Real.log ‖z - s‖ := Real.log_le_log hrpos h1
    have h4 : Real.log ‖z - s‖ ≤ Real.log M := Real.log_le_log (lt_of_lt_of_le hrpos h1) h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [neg_abs_le (Real.log r), le_abs_self (Real.log M), abs_nonneg (Real.log r),
      abs_nonneg (Real.log M)]
  set F' : ℂ → ℂ → ℂ →L[ℝ] ℝ := fun x s => reCLM.comp (ContinuousLinearMap.mul ℝ ℂ ((x - s)⁻¹)) with hF'
  have hF'bound : ∀ x s, ‖F' x s‖ ≤ ‖(x - s)⁻¹‖ := by
    intro x s
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
    simp only [hF', ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', reCLM_apply,
      Real.norm_eq_abs]
    calc |((x - s)⁻¹ * h).re| ≤ ‖(x - s)⁻¹ * h‖ := abs_re_le_norm _
      _ = ‖(x - s)⁻¹‖ * ‖h‖ := norm_mul _ _
  have hF'meas : AEStronglyMeasurable (F' z) μ := by
    have hc : Continuous fun c : ℂ => reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c) := by
      fun_prop
    exact (hc.measurable.comp (measurable_const.sub measurable_id).inv).aestronglyMeasurable
  have hdiff : ∀ᵐ s ∂μ, ∀ x ∈ ball z r, HasFDerivAt (fun w : ℂ => Real.log ‖w - s‖) (F' x s) x := by
    filter_upwards [hK] with s hsK x hx
    exact hasFDerivAt_log_norm_sub (fun h => by
      have := hfar s hsK x hx
      rw [h, sub_self, norm_zero] at this
      linarith)
  have hbd : ∀ᵐ s ∂μ, ∀ x ∈ ball z r, ‖F' x s‖ ≤ r⁻¹ := by
    filter_upwards [hK] with s hsK x hx
    refine (hF'bound x s).trans ?_
    rw [norm_inv]
    exact inv_anti₀ hrpos (hfar s hsK x hx)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := fun w s => Real.log ‖w - s‖)
    (F' := F') (bound := fun _ => r⁻¹) (ball_mem_nhds z hrpos)
    (Eventually.of_forall hFmeas) hFint hF'meas hbd (integrable_const _) hdiff
  have hint' : Integrable (F' z) μ := by
    refine Integrable.of_bound hF'meas r⁻¹ ?_
    filter_upwards [hbd] with s hs using hs z (mem_ball_self hrpos)
  have hCint : Integrable (fun s => (z - s)⁻¹) μ := by
    refine Integrable.of_bound ((measurable_const.sub measurable_id).inv.aestronglyMeasurable) r⁻¹ ?_
    filter_upwards [hK] with s hsK
    rw [norm_inv]
    exact inv_anti₀ hrpos (hfar s hsK z (mem_ball_self hrpos))
  have hval : ∫ s, F' z s ∂μ = reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (cauchyTransform μ z)) := by
    ext h
    rw [ContinuousLinearMap.integral_apply hint']
    simp only [hF', ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', reCLM_apply]
    unfold cauchyTransform
    have hre := integral_re (𝕜 := ℂ) (hCint.mul_const h)
    simp only [RCLike.re_to_complex] at hre
    rw [hre, integral_mul_const]
  rw [hval] at key
  exact key

/-- **Item (v), off the support.** If `F` is holomorphic on an open connected set `U` missing the carrier
`K` of `μ` and `F' = C[μ]` there, then `Re F - ∫ log ‖· - s‖ dμ` is constant on `U`. -/
theorem re_sub_logPotential_const (μ : Measure ℂ) [IsFiniteMeasure μ] {R : ℝ}
    (hR : ∀ᵐ s ∂μ, ‖s‖ ≤ R) {K : Set ℂ} (hK : ∀ᵐ s ∂μ, s ∈ K) (hKc : IsClosed K) {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hUK : ∀ z ∈ U, z ∉ K) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (hFd : ∀ z ∈ U, deriv F z = cauchyTransform μ z) :
    ∀ x ∈ U, ∀ y ∈ U, (F x).re - logPotential μ x = (F y).re - logPotential μ y := by
  have hder : ∀ z ∈ U, HasFDerivAt (fun w => (F w).re - logPotential μ w) (0 : ℂ →L[ℝ] ℝ) z := by
    intro z hz
    have h1 : HasDerivAt F (cauchyTransform μ z) z := by
      rw [← hFd z hz]; exact (hF.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have h2 := reCLM.hasFDerivAt.comp z (h1.hasFDerivAt.restrictScalars ℝ)
    have h3 := hasFDerivAt_logPotential μ hR hK hKc (hUK z hz)
    have h4 := h2.sub h3
    refine h4.congr_fderiv ?_
    ext h
    simp [mul_comm]
  intro x hx y hy
  have hdiff : DifferentiableOn ℝ (fun w => (F w).re - logPotential μ w) U :=
    fun z hz => (hder z hz).differentiableAt.differentiableWithinAt
  exact hU.is_const_of_fderiv_eq_zero hconn hdiff (fun z hz => (hder z hz).fderiv) hx hy

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.hasFDerivAt_logPotential
#print axioms CatalanCore.Uniform.Decay.Machine.re_sub_logPotential_const
