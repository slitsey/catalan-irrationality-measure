module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.Spectator
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryRank
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric

theorem simple_real_limit_real_on_interval {P : Parameters} {d : AlgebraicData P}
    {e : CatalanCore.Uniform.Decay.Machine.RH.Ends} (h : QuarticRegular d e)
    (I : Fin 9) {J : Set ℝ} (hJ : IsPreconnected J)
    (hJI : J ⊆ e.interval I) (hJ0 : ∀ x ∈ J, x ≠ 0) (hJca : ∀ x ∈ J, x ≠ d.ca)
    {a : ℝ} (ha : a ∈ closure J) {r : ℂ → ℂ} {y : ℂ}
    (hra : AnalyticOnNhd ℂ r {z | 0 < z.im})
    (hrq : ∀ z, 0 < z.im → d.G (r z) z=0)
    (hr : Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 y))
    (hroot : d.G y a=0) (hsimple : d.Gy y a ≠ 0) (hy : y.im=0) :
    ∀ x ∈ J, (boundaryValue r x).im=0 := by
  haveI : NeBot (𝓝[J] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
  have he : ∀ᶠ t : ℝ in 𝓝[J] a, (boundaryValue r t).im=0 := (simple_real_limit_boundary_real d hr hroot hsimple hy hrq).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,htr⟩ := ((show ∀ᶠ t in 𝓝[J] a, t ∈ J from self_mem_nhdsWithin).and he).exists
  intro x hx
  exact (boundary_reality_constant h I hJ hJI hJ0 hJca r hra hrq ht hx).mp htr

#print axioms simple_real_limit_real_on_interval
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
