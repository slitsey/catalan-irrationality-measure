module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryLimit
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex

theorem conjugate_profile_limits {r s A : ℂ → ℂ} {a : ℝ} {J : Set ℝ} {c d : ℂ}
    (ha : a ∈ closure J)
    (hr : Tendsto (fun z : ℂ => A z*r z) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 c))
    (hs : Tendsto (fun z : ℂ => A z*s z) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 d))
    (hgr : ∀ x ∈ J, HasUpperGerm r x) (hgs : ∀ x ∈ J, HasUpperGerm s x)
    (hAc : ∀ x ∈ J, ContinuousAt A (x : ℂ)) (hAr : ∀ x ∈ J, star (A x)=A x)
    (hconj : ∀ x ∈ J, star (boundaryValue r x)=boundaryValue s x) : star c=d := by
  haveI : NeBot (𝓝[J] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
  have hrl := boundary_profile_limit hr hgr hAc
  have hsl := boundary_profile_limit hs hgs hAc
  have he : (fun x : ℝ => star (A x*boundaryValue r x)) =ᶠ[𝓝[J] a]
      (fun x : ℝ => A x*boundaryValue s x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [star_mul,hAr x hx,hconj x hx]
    ring
  exact tendsto_nhds_unique (((continuous_star.tendsto c).comp hrl).congr' he) hsl

#print axioms conjugate_profile_limits
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
