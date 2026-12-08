module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.CubicCoefficient
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.DensityBasic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology

theorem cubic_bandward_coefficient_sign {V g : ℂ → ℂ}
    (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0)
    (he : (fun u => V u-V 0) =ᶠ[𝓝 (0 : ℂ)] (fun u => u^3*g u))
    (hband : ∀ᶠ t : ℝ in 𝓝[>] 0, (V (t : ℂ)).re = (V 0).re)
    (hout : ∀ᶠ t : ℝ in 𝓝[>] 0, (V ((t : ℂ)*I)).re ≤ (V 0).re) :
    (g 0).re = 0 ∧ (g 0).im < 0 := by
  have hreal : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have him : Tendsto (fun t : ℝ => (t : ℂ)*I) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    simpa only [zero_mul] using hreal.mul_const I
  have hgre : ∀ᶠ t : ℝ in 𝓝[>] 0, (g (t : ℂ)).re = 0 := by
    filter_upwards [hreal.eventually he,hband,self_mem_nhdsWithin] with t ht htb htp
    have hr := congrArg Complex.re ht
    have hmul : (((t : ℂ)^3)*g (t : ℂ)).re = t^3*(g (t : ℂ)).re := by
      rw [← Complex.ofReal_pow]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [Complex.sub_re,htb,sub_self,hmul] at hr
    exact (mul_eq_zero.mp hr.symm).resolve_left (ne_of_gt (pow_pos htp 3))
  have hgi : ∀ᶠ t : ℝ in 𝓝[>] 0, (g ((t : ℂ)*I)).im ≤ 0 := by
    filter_upwards [him.eventually he,hout,self_mem_nhdsWithin] with t ht htb htp
    have hr := congrArg Complex.re ht
    have hmul : ((((t : ℂ)*I)^3)*g ((t : ℂ)*I)).re = t^3*(g ((t : ℂ)*I)).im := by
      rw [mul_pow]
      norm_num [Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow]
    rw [Complex.sub_re,hmul] at hr
    have hle : t^3*(g ((t : ℂ)*I)).im ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hle (pow_pos htp 3)
  have hre0 : (g 0).re = 0 := tendsto_nhds_unique_of_eventuallyEq
    (Complex.continuous_re.continuousAt.tendsto.comp (hg.tendsto.comp hreal)) tendsto_const_nhds hgre
  have him0 : (g 0).im ≤ 0 := le_of_tendsto
    (Complex.continuous_im.continuousAt.tendsto.comp (hg.tendsto.comp him)) hgi
  refine ⟨hre0,lt_of_le_of_ne him0 ?_⟩
  intro hh
  apply hg0
  apply Complex.ext
  · simpa only [Complex.zero_re] using hre0
  · simpa only [Complex.zero_im] using hh

theorem zero_phase_left_endpoint_sign {V K : ℂ → ℂ} (hV : AnalyticAt ℂ V 0)
    (hK : AnalyticAt ℂ K 0) (hK0 : K 0 = 0) (hKd : deriv K 0 ≠ 0)
    (hd : deriv V =ᶠ[𝓝 (0 : ℂ)] (fun u => 2*u*K u))
    (hband : ∀ᶠ t : ℝ in 𝓝[>] 0, (V (t : ℂ)).re = (V 0).re)
    (hout : ∀ᶠ t : ℝ in 𝓝[>] 0, (V ((t : ℂ)*I)).re ≤ (V 0).re) :
    (deriv K 0).re = 0 ∧ (deriv K 0).im < 0 := by
  obtain ⟨g,hg,hg0,hge,hcoeff⟩ := cubic_leading_coefficient hV hK hK0 hKd hd
  obtain ⟨hr,hi⟩ := cubic_bandward_coefficient_sign hg.continuousAt hg0 hge hband hout
  have hcr := congrArg Complex.re hcoeff
  have hci := congrArg Complex.im hcoeff
  norm_num [Complex.mul_re,Complex.mul_im] at hcr hci
  constructor <;> linarith

theorem analytic_phase_negative_right {K : ℂ → ℂ} (hK : AnalyticAt ℂ K 0)
    (hK0 : K 0 = 0) (hd : (deriv K 0).im < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (K (t : ℂ)).im < 0 := by
  have hh : HasDerivAt (fun t : ℝ => (K (t : ℂ)).im) (deriv K 0).im 0 := by
    simpa only [Complex.ofReal_zero] using phase_im_hasDerivAt hK.differentiableAt.hasDerivAt
  have hs := hh.tendsto_slope_zero_right
  have he := hs.eventually (Iio_mem_nhds hd)
  filter_upwards [he,self_mem_nhdsWithin] with t ht htp
  have hlt : t⁻¹*(K (t : ℂ)).im < 0 := by
    simpa only [zero_add,Complex.ofReal_zero,hK0,Complex.zero_im,sub_zero,smul_eq_mul] using ht
  by_contra hn
  have hnonneg := mul_nonneg (inv_nonneg.mpr htp.le) (le_of_not_gt hn)
  exact (not_le_of_gt hlt) hnonneg

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
