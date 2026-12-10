module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Tail

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric MeasureTheory Bornology

theorem inverse_im_negative {z : ℂ} (hz : 0 < z.im) : (z⁻¹).im < 0 := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hz0)

theorem inverse_im_positive {z : ℂ} (hz : z.im < 0) : 0 < (z⁻¹).im := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  rw [Complex.inv_im]
  exact div_pos (by linarith) (Complex.normSq_pos.mpr hz0)

theorem tailPrimitive_positive_germ {T : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hsource : ∀ t ∈ Icc (0 : ℝ) T, (t : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) {L : NNReal} (hL : LipschitzOnWith L f U)
    {x : ℝ} (hx : 0 < x⁻¹ ∧ x⁻¹ < T) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → tailPrimitive f T z = H z) ∧
      (z.im < 0 → tailPrimitive f T z + 2 * Real.pi * I * z⁻¹ ^ 2 * f z⁻¹ = H z) := by
  have hx0 : x ≠ 0 := by intro he; subst x; norm_num at hx
  have hyU : ((x⁻¹ : ℝ) : ℂ) ∈ U := hsource _ ⟨hx.1.le, hx.2.le⟩
  obtain ⟨G, hG, hrel⟩ := Beta.intervalCauchy_jump hU hf hL hsource hx.1 hx.2 hyU
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have hi : AnalyticAt ℂ (fun z : ℂ => z⁻¹) (x : ℂ) := analyticAt_id.inv hxC
  have hGa : AnalyticAt ℂ G ((x : ℂ)⁻¹) := by simpa only [Complex.ofReal_inv] using hG
  have hfa : AnalyticAt ℂ f ((x : ℂ)⁻¹) := by simpa only [Complex.ofReal_inv] using hf _ hyU
  let H : ℂ → ℂ := fun z => -z⁻¹ * (∫ s in (0 : ℝ)..T, f (s : ℂ)) - z⁻¹ ^ 2 * G z⁻¹ +
    2 * Real.pi * I * z⁻¹ ^ 2 * f z⁻¹
  have hH : AnalyticAt ℂ H (x : ℂ) :=
    ((hi.neg.mul analyticAt_const).sub ((hi.pow 2).mul (hGa.comp hi))).add
      ((analyticAt_const.mul (hi.pow 2)).mul (hfa.comp hi))
  refine ⟨H, hH, ?_⟩
  intro z
  constructor
  · intro hz
    have hh := (hrel z⁻¹).2 (inverse_im_negative hz)
    dsimp only [tailPrimitive, H]
    linear_combination -z⁻¹ ^ 2 * hh
  · intro hz
    have hh := (hrel z⁻¹).1 (inverse_im_positive hz)
    dsimp only [tailPrimitive, H]
    rw [hh]

theorem intervalCauchy_eq_along {T : ℝ} (hT : 0 ≤ T) (f : ℂ → ℂ) :
    Beta.intervalCauchy f 0 T = Beta.cauchyAlong (volume.restrict (Icc (0 : ℝ) T)) Complex.ofReal
      (fun s : ℝ => f (s : ℂ)) := by
  funext z
  unfold Beta.intervalCauchy Beta.cauchyAlong
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]

theorem tailPrimitive_holo {T : ℝ} (hT : 0 ≤ T) {U : Set ℂ}
    (hsource : ∀ t ∈ Icc (0 : ℝ) T, (t : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    DifferentiableOn ℂ (tailPrimitive f T) {z | z.im ≠ 0} := by
  have hI : IntegrableOn (fun s : ℝ => f (s : ℂ)) (Icc (0 : ℝ) T) :=
    (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn hsource).integrableOn_Icc
  intro z hz
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  have hi : AnalyticAt ℂ (fun z : ℂ => z⁻¹) z := analyticAt_id.inv hz0
  have hsep : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) T)), |(z⁻¹).im| ≤ ‖(s : ℂ) - z⁻¹‖ := by
    apply ae_of_all
    intro s
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
      Complex.abs_im_le_norm ((s : ℂ) - z⁻¹)
  have hC : AnalyticAt ℂ (Beta.intervalCauchy f 0 T) z⁻¹ := by
    rw [intervalCauchy_eq_along hT f]
    exact Beta.analyticAt_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable hI
      (abs_pos.mpr (Beta.inv_im_ne_zero hz)) hsep
  exact ((hi.neg.mul analyticAt_const).sub ((hi.pow 2).mul (hC.comp hi))).differentiableAt.differentiableWithinAt

#print axioms tailPrimitive_positive_germ
#print axioms tailPrimitive_holo

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
