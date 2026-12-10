module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.PairForm
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ReciprocalGerm
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Metric Bornology
open CatalanCore.Uniform.Root.G239.Curve.EndsProof

theorem reciprocal_pair_form_from_traces {r s : ℂ → ℂ} {a ρ : ℝ} (hρ : 0 < ρ)
    (hra : AnalyticOnNhd ℂ r {z | 0 < z.im}) (hsa : AnalyticOnNhd ℂ s {z | 0 < z.im})
    (hr : Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (cobounded ℂ))
    (hs : Tendsto s (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (cobounded ℂ))
    (hgr : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)} → HasUpperGerm r x)
    (hgs : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)} → HasUpperGerm s x)
    (htrace : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)} →
      if x < a then star (boundaryValue r x)=boundaryValue s x ∧ star (boundaryValue s x)=boundaryValue r x
      else star (boundaryValue r x)=boundaryValue r x ∧ star (boundaryValue s x)=boundaryValue s x) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A (a : ℂ) ∧ AnalyticAt ℂ B (a : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im →
        (upperExtension r z)⁻¹=A z+B z*(z-a)^(1/2 : ℂ) ∧
        (upperExtension s z)⁻¹=A z-B z*(z-a)^(1/2 : ℂ) := by
  have hnr := (tendsto_norm_cobounded_atTop.comp hr).eventually_ge_atTop (2 : ℝ)
  have hns := (tendsto_norm_cobounded_atTop.comp hs).eventually_ge_atTop (2 : ℝ)
  have hnn : ∀ᶠ z in 𝓝 (a : ℂ), 0 < z.im → 2 ≤ ‖r z‖ ∧ 2 ≤ ‖s z‖ :=
    eventually_nhdsWithin_iff.mp (hnr.and hns)
  obtain ⟨δ,hδ,hall⟩ := Metric.eventually_nhds_iff_ball.mp hnn
  let η : ℝ := min ρ δ
  have hη : 0 < η := lt_min hρ hδ
  have hηρ : η ≤ ρ := min_le_left _ _
  have hηδ : η ≤ δ := min_le_right _ _
  have hsub (x : ℝ) (hx : (x : ℂ) ∈ ball (a : ℂ) η \ {(a : ℂ)}) :
      (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)} := ⟨ball_subset_ball hηρ hx.1,hx.2⟩
  have hnr0 (z : ℂ) (hz : z ∈ ball (a : ℂ) η ∩ {z : ℂ | 0 < z.im}) : r z ≠ 0 := by
    intro he
    have hh := (hall z (ball_subset_ball hηδ hz.1) hz.2).1
    norm_num [he] at hh
  have hns0 (z : ℂ) (hz : z ∈ ball (a : ℂ) η ∩ {z : ℂ | 0 < z.im}) : s z ≠ 0 := by
    intro he
    have hh := (hall z (ball_subset_ball hηδ hz.1) hz.2).2
    norm_num [he] at hh
  let f : ℂ → ℂ := fun z => (upperExtension r z)⁻¹
  let g : ℂ → ℂ := fun z => (upperExtension s z)⁻¹
  have hgerm (x : ℝ) (hx : (x : ℂ) ∈ ball (a : ℂ) η \ {(a : ℂ)}) : UpperGerm f x ∧ UpperGerm g x := by
    have hxδ := ball_subset_ball hηδ hx.1
    have hb : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (x : ℂ), 2 ≤ ‖r z‖ ∧ 2 ≤ ‖s z‖ := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxδ),self_mem_nhdsWithin] with z hz hzi
      exact hall z hz hzi
    have hbr := boundary_norm_lower (hgr x (hsub x hx)) (hb.mono (fun z hz => hz.1))
    have hbs := boundary_norm_lower (hgs x (hsub x hx)) (hb.mono (fun z hz => hz.2))
    have hxr : upperExtension r x ≠ 0 := by rw [upper_extension_real_value]; intro he; norm_num [he] at hbr
    have hxs : upperExtension s x ≠ 0 := by rw [upper_extension_real_value]; intro he; norm_num [he] at hbs
    exact ⟨upper_germ_inverse (upper_extension_upper_germ (hgr x (hsub x hx))) hxr,
      upper_germ_inverse (upper_extension_upper_germ (hgs x (hsub x hx))) hxs⟩
  have hsum (x : ℝ) (hx : (x : ℂ) ∈ ball (a : ℂ) η \ {(a : ℂ)}) : star (f x+g x)=f x+g x := by
    have ht := htrace x (hsub x hx)
    simp only [f,g,upper_extension_real_value,star_add,star_inv₀]
    split_ifs at ht
    all_goals (rw [ht.1,ht.2] <;> ring)
  have hdiff (x : ℝ) (hx : (x : ℂ) ∈ ball (a : ℂ) η \ {(a : ℂ)}) :
      star (f x-g x)=(if x < a then -((1 : ℝ) : ℂ) else ((1 : ℝ) : ℂ))*(f x-g x) := by
    have ht := htrace x (hsub x hx)
    simp only [f,g,upper_extension_real_value,star_sub,star_inv₀,Complex.ofReal_one]
    split_ifs at ht ⊢
    all_goals (rw [ht.1,ht.2] <;> ring)
  have hbr := Metric.tendsto_nhds.mp (Filter.tendsto_inv₀_cobounded.comp hr) 1 (by norm_num : (0 : ℝ) < 1)
  have hbs := Metric.tendsto_nhds.mp (Filter.tendsto_inv₀_cobounded.comp hs) 1 (by norm_num : (0 : ℝ) < 1)
  have hb : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), ‖f z‖ ≤ 1 ∧ ‖g z‖ ≤ 1 := by
    filter_upwards [hbr,hbs,self_mem_nhdsWithin] with z hzr hzs hzi
    simp only [f,g,upperExtension_upper r hzi,upperExtension_upper s hzi]
    exact ⟨by simpa only [Function.comp_def,dist_zero_right] using hzr.le,
      by simpa only [Function.comp_def,dist_zero_right] using hzs.le⟩
  exact bounded_pair_form_on_disc hη (by norm_num : |(1 : ℝ)|=1)
    (upper_extension_inverse_holo_on_disc hra hnr0) (upper_extension_inverse_holo_on_disc hsa hns0)
    hgerm hsum hdiff hb

#print axioms reciprocal_pair_form_from_traces
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked