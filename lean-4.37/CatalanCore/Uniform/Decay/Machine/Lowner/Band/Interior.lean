module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Values
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric

theorem no_upper_zero_of_positive_normal_phase {W : ℂ → ℂ} {j : ℝ}
    (hW : AnalyticAt ℂ W (j : ℂ)) (hd : 0 < (deriv W (j : ℂ)).im)
    (hb : ∀ᶠ x : ℝ in 𝓝 j, (W x).re = 0) :
    ∀ᶠ z in 𝓝 (j : ℂ), 0 < z.im → (W z).re ≠ 0 := by
  have he : ∀ᶠ z in 𝓝 (j : ℂ), AnalyticAt ℂ W z ∧ 0 < (deriv W z).im :=
    hW.eventually_analyticAt.and
      ((Complex.continuous_im.continuousAt.comp hW.deriv.continuousAt).eventually (Ioi_mem_nhds hd))
  have hc : ContinuousAt (fun p : ℝ × ℝ => (p.1 : ℂ)+(p.2 : ℂ)*I) (j,0) := by fun_prop
  have hp : ∀ᶠ p : ℝ × ℝ in 𝓝 (j,0),
      AnalyticAt ℂ W ((p.1 : ℂ)+(p.2 : ℂ)*I) ∧
        0 < (deriv W ((p.1 : ℂ)+(p.2 : ℂ)*I)).im := by
    have hct : Tendsto (fun p : ℝ × ℝ => (p.1 : ℂ)+(p.2 : ℂ)*I) (𝓝 (j,0)) (𝓝 (j : ℂ)) := by
      simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hc.tendsto
    exact hct.eventually he
  rw [nhds_prod_eq] at hp
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hp
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp hB
  have hAre : ∀ᶠ z in 𝓝 (j : ℂ), z.re ∈ A ∧ (W (z.re : ℂ)).re = 0 := by
    have hrt : Tendsto Complex.re (𝓝 (j : ℂ)) (𝓝 j) := by
      simpa only [Complex.ofReal_re] using Complex.continuous_re.tendsto (j : ℂ)
    exact hrt.eventually (inter_mem hA hb)
  have hI : ∀ᶠ z in 𝓝 (j : ℂ), z.im ∈ ball (0 : ℝ) r := by
    have hit : Tendsto Complex.im (𝓝 (j : ℂ)) (𝓝 (0 : ℝ)) := by
      simpa only [Complex.ofReal_im] using Complex.continuous_im.tendsto (j : ℂ)
    exact hit.eventually (ball_mem_nhds 0 hr)
  filter_upwards [hAre,hI] with z hz hzi
  intro hzp
  let f : ℝ → ℝ := fun t => (W ((z.re : ℂ)+(t : ℂ)*I)).re
  have htb : ∀ t ∈ Icc (0 : ℝ) z.im, t ∈ B := by
    intro t ht
    apply hrB
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    have hzr : z.im < r := by
      simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hzp] using hzi
    exact ht.2.trans_lt hzr
  have hfd : ∀ t ∈ Icc (0 : ℝ) z.im,
      HasDerivAt f (-(deriv W ((z.re : ℂ)+(t : ℂ)*I)).im) t := by
    intro t ht
    have hpt : AnalyticAt ℂ W ((z.re : ℂ)+(t : ℂ)*I) ∧
        0 < (deriv W ((z.re : ℂ)+(t : ℂ)*I)).im :=
      hAB (show (z.re,t) ∈ A ×ˢ B from ⟨hz.1,htb t ht⟩)
    have ha := hpt.1
    have hh := (ha.differentiableAt.hasDerivAt.comp (t : ℂ)
      (((hasDerivAt_id (t : ℂ)).mul_const I).const_add (z.re : ℂ))).real_of_complex
    simpa only [f,Function.comp_def,id_eq,one_mul,Complex.mul_I_re] using hh
  have hm : StrictAntiOn f (Icc 0 z.im) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hfd t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' := interior_subset ht
    rw [(hfd t ht').deriv]
    have hpt : AnalyticAt ℂ W ((z.re : ℂ)+(t : ℂ)*I) ∧
        0 < (deriv W ((z.re : ℂ)+(t : ℂ)*I)).im :=
      hAB (show (z.re,t) ∈ A ×ˢ B from ⟨hz.1,htb t ht'⟩)
    exact neg_neg_of_pos hpt.2
  have hlt := hm (left_mem_Icc.mpr hzp.le) (right_mem_Icc.mpr hzp.le) hzp
  have hf0 : f 0 = 0 := by simpa only [f,Complex.ofReal_zero,zero_mul,add_zero] using hz.2
  have hfz : f z.im = (W z).re := by dsimp only [f]; rw [Complex.re_add_im]
  rw [hf0,hfz] at hlt
  exact ne_of_lt hlt

theorem no_upper_zero_of_band_germ {W : ℂ → ℂ} {j : ℝ}
    (hW : AnalyticAt ℂ W (j : ℂ)) (hd : (deriv W (j : ℂ)).im ≠ 0)
    (hb : ∀ᶠ x : ℝ in 𝓝 j, (W x).re = 0) :
    ∀ᶠ z in 𝓝 (j : ℂ), 0 < z.im → (W z).re ≠ 0 := by
  rcases lt_or_gt_of_ne hd with hn | hp
  · have hneg : 0 < (deriv (-W) (j : ℂ)).im := by
      rw [deriv.neg,Complex.neg_im]
      exact neg_pos.mpr hn
    have hh := no_upper_zero_of_positive_normal_phase hW.neg hneg (by
      filter_upwards [hb] with x hx
      simpa only [Pi.neg_apply,Complex.neg_re,hx,neg_zero])
    filter_upwards [hh] with z hz hzu
    simpa only [Pi.neg_apply,Complex.neg_re,neg_ne_zero] using hz hzu
  · exact no_upper_zero_of_positive_normal_phase hW hp hb

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
