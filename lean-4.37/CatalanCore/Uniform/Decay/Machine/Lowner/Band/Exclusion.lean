module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Vertical
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.End

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem no_upper_zero_of_boundary_nonneg {W : ℂ → ℂ} {j : ℝ} (hj : j ≠ 0)
    (hc : ContinuousOn W finiteClosedUpper) (hd : DifferentiableOn ℂ W upper)
    (hp : ∀ᶠ z in 𝓝[upper] (j : ℂ), (deriv W z).im < 0)
    (hb : ∀ᶠ x : ℝ in 𝓝 j, 0 ≤ (W x).re) :
    ∀ᶠ z in 𝓝 (j : ℂ), 0 < z.im → 0 < (W z).re := by
  have hh := no_upper_zero_of_boundary_nonpos (W := -W) hj hc.neg hd.neg (by
    filter_upwards [hp] with z hz
    rw [deriv.neg,Complex.neg_im]
    exact neg_pos.mpr hz) (by
    filter_upwards [hb] with x hx
    simpa only [Pi.neg_apply,Complex.neg_re,neg_nonpos] using hx)
  filter_upwards [hh] with z hz hzu
  simpa only [Pi.neg_apply,Complex.neg_re,neg_lt_zero] using hz hzu

theorem continued_derivative_limit (d : Data) (h : d.Admissible) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e) :
    Tendsto (deriv (continuedPotential W)) (𝓝[upper] (j : ℂ))
      (𝓝 (boundaryTrace Θ j*zPrime d.η j)) := by
  obtain ⟨θ,hθ,heθ,hθexp⟩ := continuous_phase_extension d h hΘ.continuousOn hexp hj hp h1 he
  have hlim : Tendsto Θ (𝓝[upper] (j : ℂ)) (𝓝 (θ j)) :=
    (hθ.tendsto.mono_left nhdsWithin_le_nhds).congr' heθ
  have hval : boundaryTrace Θ j = θ j := extendFrom_eq (real_mem_closure_upper j) hlim
  rw [hval]
  have hh := hlim.mul ((zPrime_analytic_real d.η hj).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := upper)))
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [(continuedPotential_hasDerivAt hW hw).deriv,hder w hw]

theorem wrong_positive_phase_zero_exclusion (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hk : 0 < (boundaryTrace Θ j).im)
    (hb : ∀ᶠ x : ℝ in 𝓝 j, realTrace W x ≤ 0) :
    ∀ᶠ w in 𝓝[upper] (j : ℂ), (W w).re ≠ 0 := by
  have him : 0 < (boundaryTrace Θ j*zPrime d.η j).im := by
    have heq : (boundaryTrace Θ j*zPrime d.η j).im =
        (boundaryTrace Θ j).im*(d.η/2*(1+(j⁻¹)^2)) := by
      have hz : zPrime d.η (j : ℂ) = ((d.η/2*(1+(j⁻¹)^2) : ℝ) : ℂ) := by simp [zPrime]
      rw [hz]
      simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
    rw [heq]
    exact mul_pos hk (mul_pos (half_pos h.η_pos) (by nlinarith [sq_nonneg (j⁻¹)]))
  have hh := no_upper_zero_of_boundary_nonpos hj
    (continuedPotential_continuous d h hu hΘ hW hexp hder)
    (fun z hz => (continuedPotential_hasDerivAt hW hz).differentiableAt.differentiableWithinAt)
    (((Complex.continuous_im.continuousAt.tendsto.comp
      (continued_derivative_limit d h hΘ hW hexp hder hj hp h1 he))).eventually (Ioi_mem_nhds him))
    (show ∀ᶠ x : ℝ in 𝓝 j, (continuedPotential W x).re ≤ 0 from hb)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hwu
  have hlt := hw hwu
  rw [continuedPotential_eq hW.continuousOn hwu] at hlt
  exact hlt.ne

theorem wrong_negative_phase_zero_exclusion (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hk : (boundaryTrace Θ j).im < 0)
    (hb : ∀ᶠ x : ℝ in 𝓝 j, 0 ≤ realTrace W x) :
    ∀ᶠ w in 𝓝[upper] (j : ℂ), (W w).re ≠ 0 := by
  have him : (boundaryTrace Θ j*zPrime d.η j).im < 0 := by
    have heq : (boundaryTrace Θ j*zPrime d.η j).im =
        (boundaryTrace Θ j).im*(d.η/2*(1+(j⁻¹)^2)) := by
      have hz : zPrime d.η (j : ℂ) = ((d.η/2*(1+(j⁻¹)^2) : ℝ) : ℂ) := by simp [zPrime]
      rw [hz]
      simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
    rw [heq]
    exact mul_neg_of_neg_of_pos hk (mul_pos (half_pos h.η_pos) (by nlinarith [sq_nonneg (j⁻¹)]))
  have hh := no_upper_zero_of_boundary_nonneg hj
    (continuedPotential_continuous d h hu hΘ hW hexp hder)
    (fun z hz => (continuedPotential_hasDerivAt hW hz).differentiableAt.differentiableWithinAt)
    (((Complex.continuous_im.continuousAt.tendsto.comp
      (continued_derivative_limit d h hΘ hW hexp hder hj hp h1 he))).eventually (Iio_mem_nhds him))
    (show ∀ᶠ x : ℝ in 𝓝 j, 0 ≤ (continuedPotential W x).re from hb)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hwu
  have hlt := hw hwu
  rw [continuedPotential_eq hW.continuousOn hwu] at hlt
  exact hlt.ne'

theorem wrong_positive_phase_excluded (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hk : 0 < (boundaryTrace Θ j).im)
    (hb : ∀ᶠ x : ℝ in 𝓝 j, realTrace W x ≤ 0) :
    ¬ MapClusterPt ((j : ℂ) : OnePoint ℂ) (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed :=
  not_sphere_cluster_of_upper_zero_exclusion
    (wrong_positive_phase_zero_exclusion d h hu hΘ hW hexp hder hj hp h1 he hk hb)

theorem wrong_negative_phase_excluded (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hk : (boundaryTrace Θ j).im < 0)
    (hb : ∀ᶠ x : ℝ in 𝓝 j, 0 ≤ realTrace W x) :
    ¬ MapClusterPt ((j : ℂ) : OnePoint ℂ) (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed :=
  not_sphere_cluster_of_upper_zero_exclusion
    (wrong_negative_phase_zero_exclusion d h hu hΘ hW hexp hder hj hp h1 he hk hb)

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
