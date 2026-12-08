module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology

 theorem analytic_local_chord {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hd : deriv f x ≠ 0) :
    ∃ K : NNReal, ∃ U ∈ 𝓝 x,
      ∀ s ∈ U, ∀ t ∈ U, dist s t≤K*dist (f s) (f t) := by
  let g := hf.hasStrictDerivAt.localInverse f (deriv f x) x hd
  have hg : AnalyticAt ℂ g (f x) := hf.analyticAt_localInverse hd
  obtain ⟨K,V,hV,hK⟩ := hg.hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
  have hleft : ∀ᶠ z in 𝓝 x, g (f z)=z := hf.hasStrictDerivAt.eventually_left_inverse hd
  refine ⟨K,f ⁻¹' V ∩ {z | g (f z)=z},
    Filter.inter_mem (hf.continuousAt.preimage_mem_nhds hV) hleft,?_⟩
  intro s hs t ht
  have h := hK.dist_le_mul (f s) hs.1 (f t) ht.1
  rw [hs.2,ht.2] at h
  exact h

#print axioms analytic_local_chord
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc


