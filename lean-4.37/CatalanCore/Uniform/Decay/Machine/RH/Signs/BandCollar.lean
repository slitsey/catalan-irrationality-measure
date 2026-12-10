module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.BandMargin
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.PotentialIntegral

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Metric Complex MeasureTheory Bornology

theorem segment_norms_of_real_strip {a b η : ℝ}
    (hsep : ∀ x ∈ Icc a b, η < ‖(x : ℂ)‖ ∧ η < ‖(x : ℂ) - 1‖)
    {e : ℝ} (he : e ∈ Icc a b) {z : ℂ} (hz : z.re ∈ Icc a b)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    η < ‖(e : ℂ) + (t : ℂ) * (z - e)‖ ∧ η < ‖(e : ℂ) + (t : ℂ) * (z - e) - 1‖ := by
  let w : ℂ := (e : ℂ) + (t : ℂ) * (z - e)
  have hw : w.re ∈ Icc a b := by
    have hh := (convex_Icc a b).add_smul_sub_mem he hz ht
    simpa [w, smul_eq_mul] using hh
  have hh := hsep w.re hw
  constructor
  · apply hh.1.trans_le
    simpa only [Complex.norm_real, Real.norm_eq_abs] using Complex.abs_re_le_norm w
  · apply hh.2.trans_le
    rw [show (w.re : ℂ) - 1 = ((w.re - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    simpa only [Complex.sub_re, Complex.ofReal_re, Complex.one_re] using Complex.abs_re_le_norm (w - 1)

/-- One collar theorem for either sheet pair and either row band. The phase
is represented by a corrected primitive, and the inward sign comes from
the analytic continuation of the sheet difference. -/
theorem exists_sheet_band_collar {f y₀ y₁ : ℂ → ℂ}
    (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im}) {α β κ η a b : ℝ}
    (hη : 0 < η) (hab : a < b)
    (hmeet : MeetAt (1 / 2) a y₀ y₁)
    (hy₀ : DifferentiableOn ℂ y₀ {z | 0 < z.im})
    (hy₁ : DifferentiableOn ℂ y₁ {z | 0 < z.im})
    (hfd : ∀ z : ℂ, 0 < z.im → HasDerivAt f
      (y₀ z - y₁ z - (α : ℂ) / Beta.sqUpper z - (β : ℂ) / (z - 1) - (κ : ℂ) / z) z)
    (hsep : ∀ x ∈ Icc a b, η < ‖(x : ℂ)‖ ∧ η < ‖(x : ℂ) - 1‖)
    (htrace : ∀ x ∈ Ioo a b,
      correctedPotential f α β κ η x - correctedPotential f α β κ η a = 0)
    (hext : ∀ x ∈ Ioo a b, ∃ A : ℂ → ℂ, AnalyticAt ℂ A (x : ℂ) ∧
      ∀ᶠ w : ℂ in 𝓝 (x : ℂ), 0 ≤ w.im → y₀ w - y₁ w = A w)
    (hsign : ∀ x ∈ Ioo a b, 0 < -(y₀ x - y₁ x).im)
    {V : Set ℂ} (hV : IsOpen V) (hKV : Complex.ofReal '' Icc a b ⊆ V) :
    ∃ U : Set ℂ, IsOpen U ∧ IsBounded U ∧ U ⊆ {z | 0 < z.im} ∧
      closure U ⊆ V ∧
      (∀ x : ℝ, (x : ℂ) ∈ closure U ↔ x ∈ Icc a b) ∧
      (∀ x ∈ Ioo a b, ∃ r > (0 : ℝ), ball (x : ℂ) r ∩ {z : ℂ | 0 < z.im} ⊆ U) ∧
      ∀ z ∈ closure U, 0 < z.im →
        0 < (∫ t : ℝ in (0 : ℝ)..1, (z - a) *
          (y₀ ((a : ℂ) + (t : ℂ) * (z - a)) - y₁ ((a : ℂ) + (t : ℂ) * (z - a)))).re := by
  let G : ℂ → ℝ := fun z => correctedPotential f α β κ η z - correctedPotential f α β κ η a
  have hG : Continuous G := (continuous_correctedPotential hf hη).sub continuous_const
  have hnear : ∀ x ∈ Ioo a b, ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 < z.im → z.im ^ 2 < G z := by
    intro x hx
    obtain ⟨A, hA, he⟩ := hext x hx
    have hval : y₀ x - y₁ x = A x := he.self_of_nhds (by simp)
    have hApos : 0 < -(A x).im := by rw [← hval]; exact hsign x hx
    have hzero : ∀ᶠ u : ℝ in 𝓝 x, G u = 0 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
      exact htrace u hu
    have hxsep := hsep x ⟨hx.1.le, hx.2.le⟩
    have hn0 : ∀ᶠ w : ℂ in 𝓝 (x : ℂ), η < ‖w‖ :=
      continuous_norm.continuousAt.eventually (Ioi_mem_nhds hxsep.1)
    have hn1 : ∀ᶠ w : ℂ in 𝓝 (x : ℂ), η < ‖w - 1‖ :=
      (continuousAt_id.sub continuousAt_const).norm.eventually (Ioi_mem_nhds hxsep.2)
    have hder : ∀ᶠ w : ℂ in 𝓝 (x : ℂ), 0 < w.im →
        HasDerivAt (fun s : ℝ => G ((w.re : ℂ) + (s : ℂ) * I))
          (-(y₀ w - y₁ w).im) w.im := by
      filter_upwards [hn0, hn1] with w hw0 hw1 hwi
      let q : ℝ → ℂ := fun s => (w.re : ℂ) + (s : ℂ) * I
      have hq : q w.im = w := by apply Complex.ext <;> simp [q]
      have hqD : HasDerivAt q I w.im := by
        convert (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (w.re : ℂ) using 1 <;> simp [q]
      have hd := hasDerivAt_correctedPotential_line (f := f) (Y := fun z => y₀ z - y₁ z)
        (α := α) (β := β) (κ := κ) (η := η) (q := q) (v := I) (t := w.im)
        hqD (by simpa only [hq] using hwi) hη (by simpa only [hq] using hw0)
        (by simpa only [hq] using hw1) (by simpa only [hq] using hfd w hwi)
      convert hd.sub_const (correctedPotential f α β κ η a) using 1 <;> simp [hq, Complex.mul_re]
    exact upper_margin_of_sheet_difference hG hA.continuousAt he hApos hzero hder
  obtain ⟨U, hUo, hUb, hUup, hUV, hUre, hUtrace, hUcollar, hUpos⟩ :=
    exists_positive_band_collar hG hab hV hKV hnear
  refine ⟨U, hUo, hUb, hUup, hUV, hUtrace, hUcollar, ?_⟩
  intro z hz hzi
  have hnorm (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    segment_norms_of_real_strip hsep ⟨le_rfl, hab.le⟩ (hUre hz) ⟨ht.1.le, ht.2.le⟩
  rw [correctedPotential_segment_integral (f := f) (y₀ := y₀) (y₁ := y₁)
    (α := α) (β := β) (κ := κ) (η := η) (e := a)
    hf hη hmeet hy₀ hy₁ hfd hzi hnorm]
  exact hUpos z hz hzi

end CatalanCore.Uniform.Decay.Machine.RH


