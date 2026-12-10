module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.HalfPower
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex

theorem pair_coefficient_positive_im {f g A B t : ℂ}
    (hf : f=A+B*t) (hg : g=A-B*t) (hfi : f.im=0) (hgi : g.im=0)
    (horder : f.re < g.re) (htr : t.re=0) (hti : 0 < t.im) : B.re=0 ∧ 0 < B.im := by
  have he : f-g=2*B*t := by rw [hf,hg]; ring
  have hire := congrArg Complex.re he
  have hiim := congrArg Complex.im he
  norm_num only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    show (2 : ℂ).re=2 from rfl,show (2 : ℂ).im=0 from rfl,hfi,hgi,htr,mul_zero,zero_mul,zero_add,add_zero,sub_zero] at hire hiim
  constructor
  · nlinarith
  · by_contra hn; have hb : B.im ≤ 0 := le_of_not_gt hn; nlinarith

theorem half_power_coefficient_sign {f g A B : ℂ → ℂ} {a : ℝ}
    (hB : ContinuousAt B (a : ℂ)) (hBn : B a ≠ 0)
    (hform : ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im →
      f z=A z+B z*(z-a)^(1/2 : ℂ) ∧ g z=A z-B z*(z-a)^(1/2 : ℂ))
    (horder : ∀ᶠ x : ℝ in 𝓝[Set.Iio a] a,
      (f x).im=0 ∧ (g x).im=0 ∧ (f x).re < (g x).re) :
    (B a).re=0 ∧ 0 < (B a).im := by
  have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[Set.Iio a] a) (𝓝 (a : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcp : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[Set.Iio a] a) (𝓝[≠] (a : ℂ)) := by
    apply tendsto_inf.mpr
    refine ⟨hc,tendsto_principal.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_injective.ne hx.ne
  have he : ∀ᶠ x : ℝ in 𝓝[Set.Iio a] a, (B x).re=0 ∧ 0 < (B x).im := by
    filter_upwards [hcp.eventually hform,horder,self_mem_nhdsWithin] with x hx ho hxa
    have ht := halfPower_negative (sub_neg.mpr hxa)
    have ht' : (((x : ℂ)-a)^(1/2 : ℂ)).re=0 ∧ 0 < (((x : ℂ)-a)^(1/2 : ℂ)).im := by
      simpa only [Complex.ofReal_sub] using ht
    exact pair_coefficient_positive_im (hx (by simp)).1 (hx (by simp)).2 ho.1 ho.2.1 ho.2.2 ht'.1 ht'.2
  have hl : Tendsto (fun x : ℝ => B x) (𝓝[Set.Iio a] a) (𝓝 (B a)) := hB.tendsto.comp hc
  have hr : (B a).re=0 := tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp hl)
    (tendsto_const_nhds.congr' (he.mono (fun x hx => hx.1.symm)))
  have hi : 0 ≤ (B a).im := le_of_tendsto_of_tendsto tendsto_const_nhds
    (Complex.continuous_im.continuousAt.tendsto.comp hl) (he.mono (fun x hx => hx.2.le))
  refine ⟨hr,lt_of_le_of_ne hi ?_⟩
  intro hn
  apply hBn
  apply Complex.ext hr
  exact hn.symm

#print axioms pair_coefficient_positive_im
#print axioms half_power_coefficient_sign
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
