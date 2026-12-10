module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.HalfPower
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex

theorem pair_coefficient_positive_re {f g A B t : ℂ} (hf : f=A+B*t) (hg : g=A-B*t)
    (hc : star f=g) (hfi : 0 < f.im) (htr : t.re=0) (hti : 0 < t.im) : B.im=0 ∧ 0 < B.re := by
  have he : f-g=2*B*t := by rw [hf,hg]; ring
  have hire := congrArg Complex.re he
  have hiim := congrArg Complex.im he
  have hcre := congrArg Complex.re hc
  have hcim := congrArg Complex.im hc
  simp only [Complex.star_def,Complex.conj_re] at hcre
  simp only [Complex.star_def,Complex.conj_im] at hcim
  norm_num only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    show (2 : ℂ).re=2 from rfl,show (2 : ℂ).im=0 from rfl,htr,mul_zero,zero_mul,zero_add,add_zero,sub_zero] at hire hiim
  constructor
  · nlinarith
  · by_contra hn; have hb : B.re ≤ 0 := le_of_not_gt hn; nlinarith

theorem half_power_coefficient_real_pos {f g A B : ℂ → ℂ} {a : ℝ}
    (hB : ContinuousAt B (a : ℂ)) (hBn : B a ≠ 0)
    (hform : ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im →
      f z=A z+B z*(z-a)^(1/2 : ℂ) ∧ g z=A z-B z*(z-a)^(1/2 : ℂ))
    (hdata : ∀ᶠ x : ℝ in 𝓝[Set.Iio a] a, star (f x)=g x ∧ 0 < (f x).im) :
    0 < (B a).re ∧ (B a).im=0 := by
  have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[Set.Iio a] a) (𝓝 (a : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcp : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[Set.Iio a] a) (𝓝[≠] (a : ℂ)) := by
    apply tendsto_inf.mpr
    refine ⟨hc,tendsto_principal.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_injective.ne hx.ne
  have he : ∀ᶠ x : ℝ in 𝓝[Set.Iio a] a, (B x).im=0 ∧ 0 < (B x).re := by
    filter_upwards [hcp.eventually hform,hdata,self_mem_nhdsWithin] with x hx hd hxa
    have ht := halfPower_negative (sub_neg.mpr hxa)
    have ht' : (((x : ℂ)-a)^(1/2 : ℂ)).re=0 ∧ 0 < (((x : ℂ)-a)^(1/2 : ℂ)).im := by
      simpa only [Complex.ofReal_sub] using ht
    exact pair_coefficient_positive_re (hx (by simp)).1 (hx (by simp)).2 hd.1 hd.2 ht'.1 ht'.2
  have hl : Tendsto (fun x : ℝ => B x) (𝓝[Set.Iio a] a) (𝓝 (B a)) := hB.tendsto.comp hc
  have hi : (B a).im=0 := tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hl)
    (tendsto_const_nhds.congr' (he.mono (fun x hx => hx.1.symm)))
  have hr : 0 ≤ (B a).re := le_of_tendsto_of_tendsto tendsto_const_nhds
    (Complex.continuous_re.continuousAt.tendsto.comp hl) (he.mono (fun x hx => hx.2.le))
  refine ⟨lt_of_le_of_ne hr ?_,hi⟩
  intro hn
  apply hBn
  exact Complex.ext hn.symm hi

#print axioms pair_coefficient_positive_re
#print axioms half_power_coefficient_real_pos
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked