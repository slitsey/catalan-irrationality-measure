module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.InfinityTrace

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Metric Bornology

theorem infinity_difference_scaled_limit {r s F G : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) (h0 : F 0=G 0)
    (hr : ∀ᶠ u in 𝓝 (0 : ℂ), u.im < 0 → u⁻¹*r u⁻¹=F u)
    (hs : ∀ᶠ u in 𝓝 (0 : ℂ), u.im < 0 → u⁻¹*s u⁻¹=G u) :
    Tendsto (fun x : ℝ => (x : ℂ)^2*(boundaryValue r x-boundaryValue s x))
      (cobounded ℝ) (𝓝 (deriv F 0-deriv G 0)) := by
  have hi0 : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) (cobounded ℝ) (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp (Filter.tendsto_inv₀_cobounded (α := ℝ))
  have hxn : ∀ᶠ x : ℝ in cobounded ℝ, (x : ℂ) ≠ 0 := by
    filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with x hx
    have hn : x ≠ 0 := by intro hz; norm_num [hz] at hx
    exact_mod_cast hn
  have hi : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) (cobounded ℝ) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_inf.mpr
    refine ⟨hi0,tendsto_principal.mpr ?_⟩
    filter_upwards [hxn] with x hx
    exact inv_ne_zero hx
  have hlim := ((hF.differentiableAt.hasDerivAt).sub hG.differentiableAt.hasDerivAt).tendsto_slope.comp hi
  apply hlim.congr'
  filter_upwards [normalized_germ_boundary_infinity hF hr,normalized_germ_boundary_infinity hG hs,hxn]
    with x hx hy hn
  simp only [Function.comp_def]
  rw [slope_def_field]
  simp only [Pi.sub_apply,h0,sub_self,sub_zero,zero_sub]
  rw [hx,hy]
  field_simp
  <;> ring

#print axioms infinity_difference_scaled_limit

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
