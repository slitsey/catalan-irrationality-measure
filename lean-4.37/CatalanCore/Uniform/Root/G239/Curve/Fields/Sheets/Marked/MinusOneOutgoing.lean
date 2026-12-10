module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.MinusOneCoefficientSign
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.SqrtPositiveLimit
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryReality
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem minus_one_outgoing_extremes {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (hconj : ∀ x ∈ e.interval 1, ∀ i,
      star (boundaryValue (r i) x)=boundaryValue (r (Equiv.swap 0 2 i)) x)
    (hleft : ∀ x ∈ e.interval 1, (boundaryValue (r 0) x).im < 0 ∧ 0 < (boundaryValue (r 2) x).im) :
    Tendsto (fun x : ℝ => (boundaryValue (r 0) x).re) (𝓝[e.interval 2] (-1)) atTop ∧
    Tendsto (fun x : ℝ => (boundaryValue (r 2) x).re) (𝓝[e.interval 2] (-1)) atBot := by
  obtain ⟨A,B,hA,hB,hA0,hBr,_,he⟩ := minus_one_positive_coefficient h r hra hrq hri hconj hleft
  let a : ℝ := -1
  have hA' : AnalyticAt ℂ A (a : ℂ) := by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hA
  have hB' : ContinuousAt B (a : ℂ) := by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hB.continuousAt
  have hA0' : A a=0 := by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hA0
  have hBr' : 0 < (B a).re := by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hBr
  have he' : ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im →
      (upperExtension (r 0) z)⁻¹=A z+B z*(z-a)^(1/2 : ℂ) ∧
      (upperExtension (r 2) z)⁻¹=A z-B z*(z-a)^(1/2 : ℂ) := by
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one,sub_neg_eq_add] using he
  have ht0 := positive_sqrt_real_tendsto_zero hA' hB' hA0' hBr' (he'.mono (fun z hz him => (hz him).1))
  have he2 : ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im →
      -((upperExtension (r 2) z)⁻¹)=(-A z)+B z*(z-a)^(1/2 : ℂ) := by
    filter_upwards [he'] with z hz him
    rw [(hz him).2]
    ring
  have ht2 := positive_sqrt_real_tendsto_zero hA'.neg hB' (by simpa using congrArg Neg.neg hA0') hBr' he2
  have hsub : e.interval 2 ⊆ Set.Ioi a := fun x hx => hx.1
  have ht0' := ht0.mono_left (nhdsWithin_mono a hsub)
  have ht2' := ht2.mono_left (nhdsWithin_mono a hsub)
  have htop0 := ht0'.inv_tendsto_nhdsGT_zero
  have htop2 := ht2'.inv_tendsto_nhdsGT_zero
  have hr (i : Fin 4) (x : ℝ) (hx : x ∈ e.interval 2) :
      boundaryValue (r i) x=((boundaryValue (r i) x).re : ℂ) := by
    have hx0 : x ≠ 0 := by have ho := e.order.2.2.1; intro he0; rw [he0] at hx; linarith [hx.2]
    have hxca : x ≠ d.ca := by
      rcases e.order with ⟨_,_,hcb,hs,_,_,_,_⟩
      intro hec; rw [hec] at hx; linarith [hx.2,h.ca_between.1]
    have hm := boundary_all_real_of_count_four_core h r hra hrq hri 2 hx hx0 hxca (by decide) i
    exact Complex.ext (by simp) (by simpa using hm)
  refine ⟨?_,?_⟩
  · apply htop0.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change (((upperExtension (r 0) x)⁻¹).re)⁻¹=(boundaryValue (r 0) x).re
    rw [upper_extension_real_value,hr 0 x hx,← Complex.ofReal_inv,Complex.ofReal_re,inv_inv]
    simp only [Complex.ofReal_re]
  · have ht : Tendsto (fun x : ℝ => -(boundaryValue (r 2) x).re) (𝓝[e.interval 2] a) atTop := by
      apply htop2.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      change ((-((upperExtension (r 2) x)⁻¹)).re)⁻¹=-(boundaryValue (r 2) x).re
      rw [upper_extension_real_value,hr 2 x hx,← Complex.ofReal_inv,Complex.neg_re,Complex.ofReal_re,inv_neg,inv_inv]
      simp only [Complex.ofReal_re]
    simpa only [Function.comp_def,neg_neg] using tendsto_neg_atTop_atBot.comp ht

#print axioms minus_one_outgoing_extremes
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked