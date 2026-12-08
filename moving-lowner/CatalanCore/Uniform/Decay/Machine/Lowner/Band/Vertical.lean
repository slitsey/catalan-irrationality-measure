module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Closed
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric CoverAux

theorem vertical_strict_decrease {W : ℂ → ℂ} {x y : ℝ} (hy : 0 < y)
    (hc : ContinuousOn (fun t : ℝ => (W ((x : ℂ)+(t : ℂ)*I)).re) (Icc 0 y))
    (hd : ∀ t ∈ Ioo 0 y, DifferentiableAt ℂ W ((x : ℂ)+(t : ℂ)*I) ∧
      0 < (deriv W ((x : ℂ)+(t : ℂ)*I)).im) :
    (W ((x : ℂ)+(y : ℂ)*I)).re < (W (x : ℂ)).re := by
  let f : ℝ → ℝ := fun t => (W ((x : ℂ)+(t : ℂ)*I)).re
  have hm : StrictAntiOn f (Icc 0 y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    intro t ht
    rw [interior_Icc] at ht
    have hh := ((hd t ht).1.hasDerivAt.comp (t : ℂ)
      (((hasDerivAt_id (t : ℂ)).mul_const I).const_add (x : ℂ))).real_of_complex
    have he : deriv f t = -(deriv W ((x : ℂ)+(t : ℂ)*I)).im := by
      simpa only [f,Function.comp_def,id_eq,one_mul,Complex.mul_I_re] using hh.deriv
    rw [he]
    exact neg_neg_of_pos (hd t ht).2
  have hh := hm (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy
  simpa only [f,Complex.ofReal_zero,zero_mul,add_zero] using hh

theorem no_upper_zero_of_boundary_nonpos {W : ℂ → ℂ} {j : ℝ} (hj : j ≠ 0)
    (hc : ContinuousOn W finiteClosedUpper) (hd : DifferentiableOn ℂ W upper)
    (hp : ∀ᶠ z in 𝓝[upper] (j : ℂ), 0 < (deriv W z).im)
    (hb : ∀ᶠ x : ℝ in 𝓝 j, (W x).re ≤ 0) :
    ∀ᶠ z in 𝓝 (j : ℂ), 0 < z.im → (W z).re < 0 := by
  have he : ∀ᶠ z in 𝓝 (j : ℂ), z ∈ upper → 0 < (deriv W z).im :=
    eventually_nhdsWithin_iff.mp hp
  have hct : Tendsto (fun p : ℝ × ℝ => (p.1 : ℂ)+(p.2 : ℂ)*I) (𝓝 (j,0)) (𝓝 (j : ℂ)) := by
    have hh : ContinuousAt (fun p : ℝ × ℝ => (p.1 : ℂ)+(p.2 : ℂ)*I) (j,0) := by fun_prop
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hh.tendsto
  have hprod := hct.eventually he
  rw [nhds_prod_eq] at hprod
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hprod
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp hB
  have hre : Tendsto Complex.re (𝓝 (j : ℂ)) (𝓝 j) := by
    simpa only [Complex.ofReal_re] using Complex.continuous_re.tendsto (j : ℂ)
  have him : Tendsto Complex.im (𝓝 (j : ℂ)) (𝓝 (0 : ℝ)) := by
    simpa only [Complex.ofReal_im] using Complex.continuous_im.tendsto (j : ℂ)
  have hgood : ∀ᶠ z in 𝓝 (j : ℂ), z.re ∈ A ∧ (W (z.re : ℂ)).re ≤ 0 ∧ z.re ≠ 0 :=
    hre.eventually (inter_mem hA (hb.and (eventually_ne_nhds hj)))
  filter_upwards [hgood,him.eventually (ball_mem_nhds 0 hr)] with z hz hzi
  intro hzp
  have htb : ∀ t ∈ Icc (0 : ℝ) z.im, t ∈ B := by
    intro t ht
    apply hrB
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    have hzr : z.im < r := by
      simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hzp] using hzi
    exact ht.2.trans_lt hzr
  have hupper : ∀ t : ℝ, 0 < t → (z.re : ℂ)+(t : ℂ)*I ∈ upper := by
    intro t ht
    simpa only [upper,mem_setOf_eq,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] using ht
  have hcont : ContinuousOn (fun t : ℝ => (W ((z.re : ℂ)+(t : ℂ)*I)).re) (Icc 0 z.im) := by
    apply Complex.continuous_re.comp_continuousOn
    apply hc.comp (by fun_prop)
    intro t ht
    constructor
    · simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] using ht.1
    · intro heq
      have hh := congrArg Complex.re heq
      simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,Complex.zero_re] at hh
      exact hz.2.2 hh
  have hh := vertical_strict_decrease hzp hcont (by
    intro t ht
    exact ⟨hd.differentiableAt (upper_open.mem_nhds (hupper t ht.1)),
      hAB (show (z.re,t) ∈ A ×ˢ B from ⟨hz.1,htb t ⟨ht.1.le,ht.2.le⟩⟩) (hupper t ht.1)⟩)
  rw [Complex.re_add_im] at hh
  exact hh.trans_le hz.2.1

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
