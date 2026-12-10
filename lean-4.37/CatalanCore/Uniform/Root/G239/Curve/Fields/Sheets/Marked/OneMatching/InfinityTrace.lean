module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.BetaGerms

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Metric Bornology

theorem normalized_germ_boundary_infinity {r F : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0)
    (he : ∀ᶠ u in 𝓝 (0 : ℂ), u.im < 0 → u⁻¹*r u⁻¹=F u) :
    ∀ᶠ x : ℝ in cobounded ℝ, boundaryValue r x=(x : ℂ)⁻¹*F (x : ℂ)⁻¹ := by
  obtain ⟨U,hUP,hU,h0U⟩ := _root_.eventually_nhds_iff.mp (hF.eventually_analyticAt.and he)
  have hi : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) (cobounded ℝ) (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp (Filter.tendsto_inv₀_cobounded (α := ℝ))
  filter_upwards [hi.eventually (hU.mem_nhds h0U),eventually_cobounded_le_norm (1 : ℝ)] with x hxU hxB
  have hx0 : x ≠ 0 := by intro hx; norm_num [hx] at hxB
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have hix : AnalyticAt ℂ (fun z : ℂ => z⁻¹) (x : ℂ) := analyticAt_id.inv hxC
  have hGa : AnalyticAt ℂ (fun z : ℂ => z⁻¹*F z⁻¹) (x : ℂ) :=
    hix.mul ((hUP _ hxU).1.comp (f := fun z : ℂ => z⁻¹) hix)
  have hroot : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → r z=z⁻¹*F z⁻¹ := by
    have hn := (continuousAt_inv₀ hxC).eventually (hU.mem_nhds hxU)
    filter_upwards [hn] with z hzU
    intro hzUp
    have hz0 : z ≠ 0 := by intro hz; simpa [hz] using hzUp
    have hh := (hUP _ hzU).2 (inverse_im_neg hzUp)
    simp only [inv_inv] at hh
    calc
      r z=z⁻¹*(z*r z) := by rw [← mul_assoc,inv_mul_cancel₀ hz0,one_mul]
      _=z⁻¹*F z⁻¹ := congrArg (fun v => z⁻¹*v) hh
  exact boundaryValue_eq hGa hroot

#print axioms normalized_germ_boundary_infinity

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
