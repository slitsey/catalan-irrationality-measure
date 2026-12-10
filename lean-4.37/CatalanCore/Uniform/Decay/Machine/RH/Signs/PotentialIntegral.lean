module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Potential
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.MeetingLimit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Complex MeasureTheory

/-- The corrected primitive equals the real straight-segment integral from
a simple endpoint; endpoint sheet values need not be specified. -/
theorem correctedPotential_segment_integral {f y₀ y₁ : ℂ → ℂ}
    (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im}) {α β κ η e : ℝ} (hη : 0 < η)
    (hmeet : MeetAt (1 / 2) e y₀ y₁)
    (hy₀ : DifferentiableOn ℂ y₀ {z | 0 < z.im})
    (hy₁ : DifferentiableOn ℂ y₁ {z | 0 < z.im})
    (hfd : ∀ z : ℂ, 0 < z.im → HasDerivAt f
      (y₀ z - y₁ z - (α : ℂ) / Beta.sqUpper z - (β : ℂ) / (z - 1) - (κ : ℂ) / z) z)
    {z : ℂ} (hz : 0 < z.im)
    (hnorm : ∀ t ∈ Ioo (0 : ℝ) 1,
      η < ‖(e : ℂ) + (t : ℂ) * (z - e)‖ ∧
      η < ‖(e : ℂ) + (t : ℂ) * (z - e) - 1‖) :
    (∫ t : ℝ in (0 : ℝ)..1, (z - e) *
      (y₀ ((e : ℂ) + (t : ℂ) * (z - e)) - y₁ ((e : ℂ) + (t : ℂ) * (z - e)))).re =
      correctedPotential f α β κ η z - correctedPotential f α β κ η e := by
  let q : ℝ → ℂ := fun t => (e : ℂ) + (t : ℂ) * (z - e)
  let G : ℂ → ℝ := correctedPotential f α β κ η
  have hqc : Continuous q := by dsimp [q]; fun_prop
  have hGc : Continuous G := continuous_correctedPotential hf hη
  have hq0 : q 0 = e := by simp [q]
  have hq1 : q 1 = z := by simp [q]
  have hqim (t : ℝ) : (q t).im = t * z.im := by simp [q]
  have hqD (t : ℝ) : HasDerivAt q (z - e) t := by
    convert (Complex.ofRealCLM.hasDerivAt.mul_const (z - e)).const_add (e : ℂ) using 1 <;> simp [q]
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun s => G (q s)) ((z - e) * (y₀ (q t) - y₁ (q t))).re t := by
    have hqt : 0 < (q t).im := by rw [hqim]; exact mul_pos ht.1 hz
    exact hasDerivAt_correctedPotential_line (f := f) (Y := fun w => y₀ w - y₁ w)
      (α := α) (β := β) (κ := κ) (η := η) (q := q) (v := z - e) (t := t) (hqD t) hqt hη
      (hnorm t ht).1 (hnorm t ht).2 (hfd (q t) hqt)
  have hcomplex := simple_meeting_segment_integrable hmeet hy₀ hy₁ hz
  have hreal : IntervalIntegrable (fun t : ℝ => ((z - e) * (y₀ (q t) - y₁ (q t))).re) volume 0 1 :=
    ⟨hcomplex.1.re, hcomplex.2.re⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1) (hGc.comp hqc).continuousOn hder hreal
  have hre := Complex.reCLM.intervalIntegral_comp_comm hcomplex
  simp only [Complex.reCLM_apply] at hre
  have hres := hre.symm.trans hFTC
  simpa only [Function.comp_apply, hq0, hq1] using hres

end CatalanCore.Uniform.Decay.Machine.RH


