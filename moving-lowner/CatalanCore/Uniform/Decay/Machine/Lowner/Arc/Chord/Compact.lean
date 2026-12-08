module
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Set Filter Topology

/-- Local chord estimates for a compact simple curve give one global estimate. -/
 theorem chord_bound_of_local {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {f : α → ℂ} {g : α → ℝ} (hf : Continuous f) (hi : Function.Injective f)
    (hloc : ∀ x : α, ∃ K : NNReal, ∃ U ∈ 𝓝 x,
      ∀ y ∈ U, ∀ z ∈ U, dist (g y) (g z)≤K*dist (f y) (f z)) :
    ∃ K : NNReal, ∀ x y, dist (g x) (g y)≤K*dist (f x) (f y) := by
  let e : α ≃ₜ range f := (hf.isClosedEmbedding hi).isEmbedding.toHomeomorph
  let G : range f → ℝ := fun z => g (e.symm z)
  letI : CompactSpace (range f) := isCompact_iff_compactSpace.mp (isCompact_range hf)
  have hG : LocallyLipschitzOn univ G := by
    intro x hx
    obtain ⟨K,U,hU,hK⟩ := hloc (e.symm x)
    refine ⟨K,e.symm ⁻¹' U,?_,LipschitzOnWith.of_dist_le_mul ?_⟩
    · exact nhdsWithin_le_nhds (e.symm.continuous.continuousAt.preimage_mem_nhds hU)
    · intro y hy z hz
      have h := hK (e.symm y) hy (e.symm z) hz
      have hey : f (e.symm y)=y.val := congrArg Subtype.val (e.apply_symm_apply y)
      have hez : f (e.symm z)=z.val := congrArg Subtype.val (e.apply_symm_apply z)
      simpa only [G,hey,hez,Subtype.dist_eq] using h
  obtain ⟨K,hK⟩ := hG.exists_lipschitzOnWith_of_compact isCompact_univ
  refine ⟨K,fun x y => ?_⟩
  have h := hK.dist_le_mul (e x) (mem_univ _) (e y) (mem_univ _)
  simpa only [G,e.symm_apply_apply,Subtype.dist_eq,
    show (e x).val=f x from rfl,show (e y).val=f y from rfl] using h

#print axioms chord_bound_of_local
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc



