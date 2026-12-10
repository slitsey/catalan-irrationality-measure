module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.RawPotential

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Filter Topology Set MeasureTheory CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH
open PeriodContinuity

/-- The real period is a raw algebraic sheet integral; all elementary corrections cancel. -/
theorem period_eq_raw_path {P : Parameters} (S : PreparedCurve P) {a b η : ℝ}
    (ha : a ∈ S.ends.interval 1) (hb : b ∈ S.ends.interval 7)
    (hη : 0 < η) (γ γ' : ℝ → ℂ) (hc : ContinuousOn γ (Icc 0 1))
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (γ s).im)
    (hs : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).im)
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' s) s)
    (h0 : γ 0 = (a : ℂ)) (h1 : γ 1 = (b : ℂ))
    (hn0 : ∀ s ∈ Icc (0 : ℝ) 1, η < ‖γ s‖)
    (hn1 : ∀ s ∈ Icc (0 : ℝ) 1, η < ‖γ s-1‖)
    (hi : IntervalIntegrable (fun s => γ' s*(S.y 0 (γ s)-S.y 2 (γ s))) volume 0 1) :
    S.period = -(∫ s in (0 : ℝ)..1, γ' s*(S.y 0 (γ s)-S.y 2 (γ s))).re := by
  have hf : ContinuousOn (fun s => preparedPotential S η (γ s)) (Icc 0 1) :=
    (preparedPotential_continuous S hη).continuousOn.comp hc (fun _ _ => Set.mem_univ _)
  have hder : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => preparedPotential S η (γ s))
        (γ' s*(S.y 0 (γ s)-S.y 2 (γ s))).re s := by
    intro s hss
    exact preparedPotential_derivative S (hd s hss) (hs s hss) hη
      (hn0 s ⟨hss.1.le,hss.2.le⟩) (hn1 s ⟨hss.1.le,hss.2.le⟩)
  have hir : IntervalIntegrable
      (fun s => (γ' s*(S.y 0 (γ s)-S.y 2 (γ s))).re) volume 0 1 := ⟨hi.1.re,hi.2.re⟩
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1) hf hder hir
  have ha0 := (row_band_regular S (Or.inl rfl) ha).2.1
  have ha1 := (row_band_regular S (Or.inl rfl) ha).2.2
  have hb0 := (row_band_regular S (Or.inr rfl) hb).2.1
  have hb1 := (row_band_regular S (Or.inr rfl) hb).2.2
  have haη0 : η ≤ ‖(a : ℂ)‖ := by simpa only [h0] using (hn0 0 (by norm_num)).le
  have haη1 : η ≤ ‖(a : ℂ)-1‖ := by simpa only [h0] using (hn1 0 (by norm_num)).le
  have hbη0 : η ≤ ‖(b : ℂ)‖ := by simpa only [h1] using (hn0 1 (by norm_num)).le
  have hbη1 : η ≤ ‖(b : ℂ)-1‖ := by simpa only [h1] using (hn1 1 (by norm_num)).le
  rw [h0,h1,preparedPotential_real S hb0 hb1 hbη0 hbη1,
    preparedPotential_real S ha0 ha1 haη0 haη1,left_row_potential_zero S ha,sub_zero] at hh
  rw [period_eq_neg_right_potential S hb,← hh]
  congr 1
  exact intervalIntegral.intervalIntegral_re hi

#print axioms period_eq_raw_path
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
