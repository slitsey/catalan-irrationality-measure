module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.MobiusPolynomial
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.SectionLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryLimit
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Metric Polynomial Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem tendsto_cobounded_sub_const {α : Type*} {l : Filter α} {r : α → ℂ}
    (hr : Tendsto r l (cobounded ℂ)) (c : ℂ) : Tendsto (fun z => r z-c) l (cobounded ℂ) := by
  apply (Filter.hasBasis_cobounded_norm (E := ℂ)).tendsto_right_iff.mpr
  intro R hR
  filter_upwards [(tendsto_norm_cobounded_atTop.comp hr).eventually_ge_atTop (R+‖c‖)] with z hz
  change R+‖c‖ ≤ ‖r z‖ at hz
  have hh := norm_add_le (r z-c) c
  rw [sub_add_cancel] at hh
  linarith

theorem mobius_upper_limits {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (a : ℝ) (hpoint : d.G Complex.I a ≠ 0)
    (r : Fin 4 → ℂ → ℂ) (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z)) :
    ∃ v : Fin 4 → ℂ,
      (∀ i, (mobiusPolynomial d a).IsRoot (v i) ∧
        Tendsto (fun z : ℂ => (r i z-Complex.I)⁻¹) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (v i))) ∧
      mobiusPolynomial d a=C (d.G Complex.I a)*∏ i : Fin 4, (X-C (v i)) := by
  have hG : ContinuousAt (fun z : ℂ => d.G Complex.I z) (a : ℂ) := by
    simpa only [mobius_coefficient_four] using (mobius_coefficient_continuous d 4).continuousAt
  obtain ⟨δ,hδ,hδall⟩ := Metric.eventually_nhds_iff_ball.mp (hG.eventually (isOpen_ne.mem_nhds hpoint))
  let U : Set ℂ := ball (a : ℂ) δ ∩ {z : ℂ | 0 < z.im}
  have hfilter : 𝓝[U] (a : ℂ)=𝓝[{z : ℂ | 0 < z.im}] (a : ℂ) :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a : ℂ) hδ))
  have hcl : (a : ℂ) ∈ closure U := by
    apply mem_closure_iff_nhdsWithin_neBot.mpr
    rw [hfilter]
    exact upper_real_nhds_neBot a
  have hnr (i : Fin 4) (z : ℂ) (hz : z ∈ U) : r i z-Complex.I ≠ 0 := by
    intro he
    apply hδall z hz.1
    rw [← sub_eq_zero.mp he]
    exact hrq i z hz.2
  let R : Fin 4 → ℂ → ℂ := fun i z => (r i z-Complex.I)⁻¹
  have hRc (i : Fin 4) : ContinuousOn (R i) U := by
    have hc : ContinuousOn (r i) U := (hra i).continuousOn.mono (fun z hz => hz.2)
    exact (hc.sub continuousOn_const).inv₀ (hnr i)
  have hl : (mobiusPolynomial d a).coeff 4 ≠ 0 := by rwa [mobius_coefficient_four]
  have hdeg : ∀ᶠ z in 𝓝 (a : ℂ), (mobiusPolynomial d z).natDegree=4 := by
    have hn := (mobius_coefficient_continuous d 4).continuousAt.eventually (isOpen_ne.mem_nhds hl)
    filter_upwards [hn] with z hz
    exact natDegree_eq_of_le_of_coeff_ne_zero (mobius_degree_le d z) hz
  have hroots (i : Fin 4) : ∀ᶠ z in 𝓝[U] (a : ℂ), (mobiusPolynomial d z).IsRoot (R i z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    change (mobiusPolynomial d z).eval ((r i z-Complex.I)⁻¹)=0
    rw [mobius_polynomial_rescaling d z _ (inv_ne_zero (hnr i z hz)),inv_inv]
    have he : Complex.I+(r i z-Complex.I)=r i z := by ring
    rw [he,hrq i z hz.2,mul_zero]
  have hinj : ∀ᶠ z in 𝓝[U] (a : ℂ), Function.Injective (fun i => R i z) := by
    filter_upwards [self_mem_nhdsWithin,(eventually_ne_nhds (upper_ne_real h.w_im a).symm).filter_mono nhdsWithin_le_nhds] with z hz hzw
    intro i j he
    apply hri z hz.2 hzw
    have hh : r i z-Complex.I=r j z-Complex.I := inv_injective he
    linear_combination hh
  obtain ⟨v,hv,hf⟩ := quartic_sections_limit_factorization ((convex_ball (a : ℂ) δ).inter (convex_halfSpace_im_gt 0)) hcl R hRc
    (fun i hi => (mobius_coefficient_continuous d i).continuousAt) hl hdeg hroots hinj
  refine ⟨v,?_,by simpa only [mobius_coefficient_four] using hf⟩
  intro i
  refine ⟨(hv i).1,?_⟩
  have ht : Tendsto (R i) (𝓝[U] (a : ℂ)) (𝓝 (v i)) := (hv i).2
  rw [hfilter] at ht
  exact ht

#print axioms mobius_upper_limits
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked