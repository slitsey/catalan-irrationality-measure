module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RealGerms
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryRealAnalytic
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric

theorem simple_limit_upper_germ {P : Parameters} (d : AlgebraicData P)
    {a : ℝ} {r : ℂ → ℂ} {y : ℂ}
    (hr : Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 y))
    (hroot : d.G y a=0) (hsimple : d.Gy y a ≠ 0)
    (hrq : ∀ z, 0 < z.im → d.G (r z) z=0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ F a=y ∧
      (∀ᶠ z in 𝓝 (a : ℂ), d.G (F z) z=0) ∧
      ∀ᶠ z in 𝓝 (a : ℂ), 0 < z.im → r z=F z := by
  obtain ⟨F,hF,hFy,hFq,hFu⟩ := quartic_local_root d hroot hsimple
  have hlim : Tendsto F (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 y) := by
    simpa only [hFy] using hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he := roots_eventually_equal d (tendsto_id.mono_left nhdsWithin_le_nhds) hr hlim
    hroot hsimple (by filter_upwards [self_mem_nhdsWithin] with z hz; exact hrq z hz)
    (hFq.filter_mono nhdsWithin_le_nhds)
  exact ⟨F,hF,hFy,hFq,eventually_nhdsWithin_iff.mp he⟩

theorem simple_real_limit_boundary_real {P : Parameters} (d : AlgebraicData P)
    {a : ℝ} {r : ℂ → ℂ} {y : ℂ}
    (hr : Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 y))
    (hroot : d.G y a=0) (hsimple : d.Gy y a ≠ 0) (hy : y.im=0)
    (hrq : ∀ z, 0 < z.im → d.G (r z) z=0) :
    ∀ᶠ t : ℝ in 𝓝 a, (boundaryValue r t).im=0 := by
  obtain ⟨F,hF,hFy,hFq,he⟩ := simple_limit_upper_germ d hr hroot hsimple hrq
  have hreal := real_root_germ_real d hF.continuousAt hFq
    (by simpa only [hFy] using hsimple) (by simpa only [hFy] using hy)
  filter_upwards [boundaryValue_real_germ hF he,hreal] with t ht htr
  rw [ht]
  exact htr

#print axioms simple_limit_upper_germ
#print axioms simple_real_limit_boundary_real
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
