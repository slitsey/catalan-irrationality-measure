module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.CubicSigns

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology
open scoped ComplexConjugate

theorem cubic_bandleft_coefficient_sign {V g : ℂ → ℂ}
    (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0)
    (he : (fun u => V u-V 0) =ᶠ[𝓝 (0 : ℂ)] (fun u => u^3*g u))
    (hband : ∀ᶠ t : ℝ in 𝓝[>] 0, (V ((t : ℂ)*I)).re = (V 0).re)
    (hout : ∀ᶠ t : ℝ in 𝓝[>] 0, (V (t : ℂ)).re ≥ (V 0).re) :
    0 < (g 0).re ∧ (g 0).im = 0 := by
  let q : ℂ → ℂ := fun u => I*conj u
  let F : ℂ → ℂ := fun u => -conj (V (q u))
  let G : ℂ → ℂ := fun u => -I*conj (g (q u))
  have hq0 : q 0 = 0 := by simp [q]
  have hq : ContinuousAt q 0 := by fun_prop
  have hqr : ∀ t : ℝ, q (t : ℂ) = (t : ℂ)*I := by intro t; simp [q,mul_comm]
  have hqi : ∀ t : ℝ, q ((t : ℂ)*I) = (t : ℂ) := by
    intro t
    simp only [q,map_mul,Complex.conj_ofReal,Complex.conj_I]
    calc
      I*((t : ℂ)*-I) = -I^2*(t : ℂ) := by ring
      _ = (t : ℂ) := by rw [Complex.I_sq]; ring
  have hG : ContinuousAt G 0 := by
    apply continuousAt_const.mul
    apply Complex.continuous_conj.continuousAt.comp
    apply ContinuousAt.comp (f := q) (show ContinuousAt g (q 0) by simpa only [hq0] using hg) hq
  have hconj : conj (g 0) ≠ 0 := by
    intro hh
    apply hg0
    have hh' := congrArg (fun z : ℂ => conj z) hh
    simpa using hh'
  have hG0 : G 0 ≠ 0 := by
    change -I*conj (g (q 0)) ≠ 0
    rw [hq0]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hconj
  have hFe : (fun u => F u-F 0) =ᶠ[𝓝 (0 : ℂ)] (fun u => u^3*G u) := by
    have ht : Tendsto q (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by simpa only [hq0] using hq.tendsto
    filter_upwards [ht.eventually he] with u hu
    change -conj (V (q u))- -conj (V (q 0)) = u^3*(-I*conj (g (q u)))
    rw [hq0]
    have hh := congrArg (fun z : ℂ => -conj z) hu
    have hi3 : (-I : ℂ)^3 = I := by norm_num [pow_succ]
    simp only [map_sub,map_mul,map_pow,q,Complex.conj_I,Complex.conj_conj,mul_pow,hi3,neg_sub] at hh
    linear_combination hh
  have hbr : ∀ᶠ t : ℝ in 𝓝[>] 0, (F (t : ℂ)).re = (F 0).re := by
    filter_upwards [hband] with t ht
    simpa only [F,hqr,hq0,Complex.neg_re,Complex.conj_re] using congrArg Neg.neg ht
  have hor : ∀ᶠ t : ℝ in 𝓝[>] 0, (F ((t : ℂ)*I)).re ≤ (F 0).re := by
    filter_upwards [hout] with t ht
    simpa only [F,hqi,hq0,Complex.neg_re,Complex.conj_re] using neg_le_neg ht
  obtain ⟨hr,hi⟩ := cubic_bandward_coefficient_sign hG hG0 hFe hbr hor
  dsimp only [G] at hr hi
  simp only [hq0,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,neg_zero,Complex.conj_re,Complex.conj_im,mul_zero,zero_mul,
    sub_zero,zero_sub,neg_mul,one_mul,neg_neg,add_zero,zero_add] at hr hi
  exact ⟨by linarith,by linarith⟩

theorem zero_phase_right_endpoint_sign {V K : ℂ → ℂ} (hV : AnalyticAt ℂ V 0)
    (hK : AnalyticAt ℂ K 0) (hK0 : K 0 = 0) (hKd : deriv K 0 ≠ 0)
    (hd : deriv V =ᶠ[𝓝 (0 : ℂ)] (fun u => 2*u*K u))
    (hband : ∀ᶠ t : ℝ in 𝓝[>] 0, (V ((t : ℂ)*I)).re = (V 0).re)
    (hout : ∀ᶠ t : ℝ in 𝓝[>] 0, (V (t : ℂ)).re ≥ (V 0).re) :
    0 < (deriv K 0).re ∧ (deriv K 0).im = 0 := by
  obtain ⟨g,hg,hg0,hge,hcoeff⟩ := cubic_leading_coefficient hV hK hK0 hKd hd
  obtain ⟨hr,hi⟩ := cubic_bandleft_coefficient_sign hg.continuousAt hg0 hge hband hout
  have hcr := congrArg Complex.re hcoeff
  have hci := congrArg Complex.im hcoeff
  norm_num [Complex.mul_re,Complex.mul_im] at hcr hci
  constructor <;> linarith

theorem analytic_phase_positive_imaginary {K : ℂ → ℂ} (hK : AnalyticAt ℂ K 0)
    (hK0 : K 0 = 0) (hd : 0 < (deriv K 0).re) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (K ((t : ℂ)*I)).im := by
  let F : ℂ → ℂ := fun u => -K (u*I)
  have hlin : HasDerivAt (fun u : ℂ => u*I) I 0 := by
    simpa only [one_mul,id_eq] using (hasDerivAt_id (0 : ℂ)).mul_const I
  have hkd : HasDerivAt K (deriv K 0) ((0 : ℂ)*I) := by
    simpa only [zero_mul] using hK.differentiableAt.hasDerivAt
  have hfd : HasDerivAt F (-(deriv K 0*I)) 0 := (hkd.comp (0 : ℂ) hlin).neg
  have hFa : AnalyticAt ℂ F 0 := by
    have hk : AnalyticAt ℂ K ((0 : ℂ)*I) := by simpa only [zero_mul] using hK
    exact (AnalyticAt.comp (f := fun u : ℂ => u*I) hk (analyticAt_id.mul analyticAt_const)).neg
  have hf0 : F 0 = 0 := by simp only [F,zero_mul,hK0,neg_zero]
  have hfi : (deriv F 0).im < 0 := by
    rw [hfd.deriv,Complex.neg_im,Complex.mul_I_im]
    exact neg_neg_of_pos hd
  have hh := analytic_phase_negative_right hFa hf0 hfi
  filter_upwards [hh] with t ht
  simpa only [F,Complex.neg_im,neg_lt_zero] using ht

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
