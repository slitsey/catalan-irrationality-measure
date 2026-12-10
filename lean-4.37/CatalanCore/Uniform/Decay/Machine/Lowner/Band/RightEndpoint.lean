module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.LeftEndpoint
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.RightCubicSigns

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric CoverAux

theorem zero_phase_right_has_positive_band_point (d : Data) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {l r : ℝ} (hlr : l < r) (hp : CoverAux.eval d.P (r : ℂ) ≠ 0)
    (h1 : r ≠ 1) (he : r ≠ d.e) (hH : CoverAux.eval d.H (r : ℂ) ≠ 0)
    (hc : d.roots.count r = 1) (hphase : rawPhase d Θ r = 0)
    (hband : ∀ x ∈ Icc l r, rawTrace d W x = 0)
    (hout : ∀ x > r, 0 ≤ rawTrace d W x) :
    ∃ x ∈ Ioo l r, 0 < (rawPhase d Θ x).im := by
  let j := rawLift d r
  have hj : 0 < j := rawLift_pos d h.η_pos r
  have hJ : d.realProjection j = r := rawLift_projection d h.η_pos r
  have hzero : Tendsto Θ (𝓝[upper] (j : ℂ)) (𝓝 0) := by
    have hh := rawPhase_upper_limit d h hΘ.continuousOn hexp hp h1 he
    rwa [hphase] at hh
  obtain ⟨K,V,hK,hK0,hKd,hKe,hV,hVe,hVd⟩ := simple_phase_potential_extension d h hW hexp hder hj.ne'
    (by simpa only [hJ] using hp) (by simpa only [hJ] using h1) (by simpa only [hJ] using he)
    (by simpa only [hJ] using hH) (by simpa only [hJ] using hc) hzero
  obtain ⟨R,hR,hVR⟩ := quarter_raw_potential_germ d h hj hW.continuousOn
    (continuedPotential_continuous d h hu hΘ hW hexp hder) hV hVe
  obtain ⟨S,hS,hKS⟩ := quarter_raw_phase_germ d h hj hΘ.continuousOn hexp
    (by simpa only [hJ] using hp) (by simpa only [hJ] using h1) (by simpa only [hJ] using he) hK hKe
  have hV0 : (V 0).re = 0 := by
    have hh := hVR 0 ⟨mem_ball_self hR,zero_mem_closure_quarter⟩ (by simp)
    simpa only [hJ,zero_pow (by decide : (2 : ℕ) ≠ 0),Complex.zero_re,add_zero,
      hband r (right_mem_Icc.mpr hlr.le)] using hh
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < R ∧ t < S ∧ t < 1 ∧ t < r-l := by
    have htR : ∀ᶠ t : ℝ in 𝓝 0, t < R := Iio_mem_nhds hR
    have htS : ∀ᶠ t : ℝ in 𝓝 0, t < S := Iio_mem_nhds hS
    have ht1 : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)
    have htl : ∀ᶠ t : ℝ in 𝓝 0, t < r-l := Iio_mem_nhds (sub_pos.mpr hlr)
    filter_upwards [self_mem_nhdsWithin,htR.filter_mono nhdsWithin_le_nhds,
      htS.filter_mono nhdsWithin_le_nhds,ht1.filter_mono nhdsWithin_le_nhds,
      htl.filter_mono nhdsWithin_le_nhds] with t ht htR htS ht1 htl
    exact ⟨ht,htR,htS,ht1,htl⟩
  have htreal : ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ closure quarter := by
    intro t ht
    exact mem_closure_quarter_of_nonneg (by simpa) (by simp)
  have htimag : ∀ t : ℝ, 0 ≤ t → (t : ℂ)*I ∈ closure quarter := by
    intro t ht
    apply mem_closure_quarter_of_nonneg <;> simpa
  have hbr : ∀ᶠ t : ℝ in 𝓝[>] 0, (V ((t : ℂ)*I)).re = (V 0).re := by
    filter_upwards [hsmall] with t ht
    have htu : (t : ℂ)*I ∈ ball (0 : ℂ) R := by
      simpa only [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos ht.1,Complex.norm_I,mul_one] using ht.2.1
    have hui : (((t : ℂ)*I)^2).im = 0 := by simp [mul_pow,← Complex.ofReal_pow]
    have hur : (((t : ℂ)*I)^2).re = -t^2 := by simp [mul_pow,← Complex.ofReal_pow]
    have hx : r+ -t^2 ∈ Icc l r := by
      constructor
      · have hh : t^2 < t := by nlinarith [ht.1,ht.2.2.2.1]
        linarith [ht.2.2.2.2]
      · nlinarith [sq_nonneg t]
    rw [hV0,hVR _ ⟨htu,htimag t ht.1.le⟩ hui,hJ,hur,hband _ hx]
  have hor : ∀ᶠ t : ℝ in 𝓝[>] 0, (V (t : ℂ)).re ≥ (V 0).re := by
    filter_upwards [hsmall] with t ht
    have htu : (t : ℂ) ∈ ball (0 : ℂ) R := by
      simpa only [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1] using ht.2.1
    have hh := hVR (t : ℂ) ⟨htu,htreal t ht.1.le⟩ (by simp [← Complex.ofReal_pow])
    rw [hV0,hh,hJ]
    simp only [← Complex.ofReal_pow,Complex.ofReal_re]
    exact hout _ (by nlinarith [sq_pos_of_pos ht.1])
  have hsign := (zero_phase_right_endpoint_sign hV hK hK0 hKd hVd hbr hor).1
  obtain ⟨t,ht,hpos⟩ := (hsmall.and (analytic_phase_positive_imaginary hK hK0 hsign)).exists
  have htu : (t : ℂ)*I ∈ ball (0 : ℂ) S := by
    simpa only [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ht.1,Complex.norm_I,mul_one] using ht.2.2.1
  have hui : (((t : ℂ)*I)^2).im = 0 := by simp [mul_pow,← Complex.ofReal_pow]
  have hur : (((t : ℂ)*I)^2).re = -t^2 := by simp [mul_pow,← Complex.ofReal_pow]
  have hkt := hKS _ ⟨htu,htimag t ht.1.le⟩ hui
  have hx : r+ -t^2 ∈ Ioo l r := by
    constructor
    · have hh : t^2 < t := by nlinarith [ht.1,ht.2.2.2.1]
      linarith [ht.2.2.2.2]
    · nlinarith [sq_pos_of_pos ht.1]
  refine ⟨r+ -t^2,hx,?_⟩
  simpa only [hkt,hJ,hur] using hpos

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
