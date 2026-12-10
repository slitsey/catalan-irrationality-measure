module
public import Mathlib
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Filter Topology

theorem continuousOn_zero_of_except_interior {f : ℝ → ℂ} {a b c : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hac : a<c) (hcb : c<b)
    (hz : ∀ s∈Icc a b,s≠c → f s=0) : ∀ s∈Icc a b,f s=0 := by
  intro s hs
  by_cases hsc : s=c
  · subst s
    have hc := hf.continuousAt (Icc_mem_nhds hac hcb)
    have ht : Tendsto f (𝓝[≠] c) (𝓝 (f c)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have he : f=ᶠ[𝓝[≠] c] (fun _ => (0 : ℂ)) := by
      have hm0 : ∀ᶠ x in 𝓝 c,x∈Icc a b := Icc_mem_nhds hac hcb
      have hm : ∀ᶠ x in 𝓝[≠] c,x∈Icc a b := hm0.filter_mono nhdsWithin_le_nhds
      filter_upwards [hm,self_mem_nhdsWithin] with x hx hxc
      exact hz x hx hxc
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)
  · exact hz s hs hsc

#print axioms continuousOn_zero_of_except_interior
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
