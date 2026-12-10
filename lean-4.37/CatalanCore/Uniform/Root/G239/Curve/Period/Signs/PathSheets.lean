module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HighPath

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Filter Topology Set MeasureTheory CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH
open PeriodContinuity

/-- Sheet continuity along an upper path includes its two real row-band endpoints. -/
theorem sheet_on_upper_path_continuous {P : Parameters} (S : PreparedCurve P)
    {a b : ℝ} (ha : a ∈ S.ends.interval 1) (hb : b ∈ S.ends.interval 7)
    (γ : ℝ → ℂ) (hc : Continuous γ)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (γ s).im)
    (hs : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).im)
    (h0 : γ 0 = (a : ℂ)) (h1 : γ 1 = (b : ℂ)) (k : Fin 4) :
    Continuous (fun s : unitInterval => S.y k (γ s)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hc' : Continuous (fun s : unitInterval => γ s) := hc.comp continuous_subtypeVal
  have hreal {q : unitInterval} {x : ℝ} {I : Fin 9} (heq : γ q = (x : ℂ))
      (hx : x ∈ S.ends.interval I) (hx0 : x ≠ 0) :
      ContinuousAt (fun s : unitInterval => S.y k (γ s)) q := by
    obtain ⟨F,hF,he⟩ := (S.sheets.y_real I x hx hx0 k).1
    have hFc : ContinuousAt F (γ q) := by rw [heq]; exact hF.continuousAt
    have ht := (hc'.tendsto q).eventually (by rw [heq]; exact he)
    apply (hFc.comp (f := fun s : unitInterval => γ s) hc'.continuousAt).congr
    filter_upwards [ht] with v hv
    exact (hv (hu v v.property)).symm
  by_cases hsz : s = 0
  · subst s
    exact hreal h0 ha (row_band_regular S (Or.inl rfl) ha).2.1
  by_cases hso : s = 1
  · subst s
    exact hreal h1 hb (row_band_regular S (Or.inr rfl) hb).2.1
  have hss : (s : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact lt_of_le_of_ne s.property.1 (fun h => hsz (Subtype.ext h.symm))
    · exact lt_of_le_of_ne s.property.2 (fun h => hso (Subtype.ext h))
  exact ((S.sheets.y_holo k).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hs s hss))).continuousAt.comp
      (f := fun s : unitInterval => γ s) hc'.continuousAt

noncomputable def rawHighIntegrand {P : Parameters} (S : PreparedCurve P) (s : ℝ) : ℂ :=
  highPathDeriv s*(S.y 0 (highPath s)-S.y 2 (highPath s))

theorem rawHighIntegrand_integrable {P : Parameters} (S : PreparedCurve P)
    (ha : (-3 : ℝ) ∈ S.ends.interval 1) (hb : (3 : ℝ) ∈ S.ends.interval 7) :
    IntervalIntegrable (rawHighIntegrand S) volume 0 1 := by
  have hsheet (k : Fin 4) : Continuous (fun s : unitInterval => S.y k (highPath s)) :=
    sheet_on_upper_path_continuous S ha hb highPath highPath_continuous
      (fun s hs => highPath_upper hs) (fun s hs => highPath_strict hs)
      (by simp) (by simp) k
  have hd : Continuous (fun s : unitInterval => highPathDeriv s) := by
    unfold highPathDeriv; fun_prop
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1),continuousOn_iff_continuous_domRestrict]
  exact hd.mul ((hsheet 0).sub (hsheet 2))

theorem period_eq_high_path {P : Parameters} (S : PreparedCurve P)
    (ha : (-3 : ℝ) ∈ S.ends.interval 1) (hb : (3 : ℝ) ∈ S.ends.interval 7) :
    S.period = -(∫ s in (0 : ℝ)..1, rawHighIntegrand S s).re := by
  apply period_eq_raw_path S ha hb (η := 1/2) (by norm_num)
    highPath highPathDeriv highPath_continuous.continuousOn
    (fun s hs => highPath_upper hs) (fun s hs => highPath_strict hs)
    (fun s hs => highPath_deriv s) (by simp) (by simp)
    (fun s hs => (highPath_pole_distance hs).1)
    (fun s hs => (highPath_pole_distance hs).2)
    (rawHighIntegrand_integrable S ha hb)

#print axioms period_eq_high_path
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
