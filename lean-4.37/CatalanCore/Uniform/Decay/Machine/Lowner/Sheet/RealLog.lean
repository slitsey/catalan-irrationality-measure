module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ArcLog
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex

/-- Rotating the upper arc into the right half-plane avoids the principal-log
cut even at its real endpoint. -/
theorem rotated_arc_slit (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {x : ℝ} (hx : x ≠ J) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    -I * (L.γ (t : ℂ) - (x : ℂ)) ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  by_cases ht1 : t < 1
  · left
    simpa using hup t ⟨ht.1, ht1⟩
  · have he : t = 1 := le_antisymm ht.2 (le_of_not_gt ht1)
    subst t
    right
    simp only [ofReal_one, hJ, neg_mul, I_mul_re, I_mul_im, sub_re, sub_im,
      ofReal_re, ofReal_im, sub_self, neg_im]
    exact neg_ne_zero.mpr (sub_ne_zero.mpr hx.symm)

theorem real_not_mem_arc (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {x : ℝ} (hx : x ≠ J) : (x : ℂ) ∉ L.range := by
  rintro ⟨t, ht, he⟩
  change L.γ (t : ℂ) = (x : ℂ) at he
  by_cases ht1 : t < 1
  · have hp := hup t ⟨ht.1, ht1⟩
    rw [he, ofReal_im] at hp
    exact lt_irrefl 0 hp
  · have he1 : t = 1 := le_antisymm ht.2 (le_of_not_gt ht1)
    subst t
    simp only [ofReal_one, hJ, ofReal_inj] at he
    exact hx he.symm

/-- An explicit principal-log formula fixes the physical real boundary on both
sides of J; no slit-domain connectedness is used. -/
theorem arcLog_real (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {x : ℝ} (hx : x ≠ J) :
    arcLog L (x : ℂ) = Complex.log (-I * ((J : ℂ) - (x : ℂ))) -
      Complex.log (-I * (L.γ 0 - (x : ℂ))) := by
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := rotated_arc_slit L hJ hup hx ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.log (-I * (L.γ (s : ℂ) - (x : ℂ))))
        (deriv L.γ (t : ℂ) / (L.γ (t : ℂ) - (x : ℂ))) t := by
    intro t ht
    have hγ := (L.hasStrictDerivAt ht).hasDerivAt.comp_ofReal
    have hh := ((hγ.sub_const (x : ℂ)).const_mul (-I)).clog_real (hs t ht)
    convert hh using 1
    field_simp
  have hint : IntervalIntegrable
      (fun t : ℝ => deriv L.γ (t : ℂ) / (L.γ (t : ℂ) - (x : ℂ))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply (L.continuousAt_deriv ht).comp Complex.continuous_ofReal.continuousAt |>.div
      (((L.hasStrictDerivAt ht).hasDerivAt.comp_ofReal).continuousAt.sub_const (x : ℂ))
    exact sub_ne_zero.mpr (fun he => real_not_mem_arc L hJ hup hx ⟨t, ht, he⟩)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa only [uIcc_of_le zero_le_one] using ht)) hint
  simpa only [arcLog, ofReal_one, ofReal_zero, hJ] using he

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.arcLog_real
