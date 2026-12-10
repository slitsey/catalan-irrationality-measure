module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealGapExterior
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex Filter Topology
open CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner
 theorem numbersIntervalSystem_axis {D : ClassDRationalDesign} (n : Numbers D) (A : AnalyticLeg)
    (ha : A.γ 0=(n.data.ξ:ℂ)+(n.data.η:ℂ)*I) (hJ : A.γ 1=(n.J:ℂ))
    (hup : ∀ t∈Ico (0:ℝ) 1,0<(A.γ (t:ℂ)).im)
    (L h hh hstart hfinish hrange harc)
    (heq : ∀ i, (L i).range=Complex.ofReal '' Icc i.val.1 i.val.2)
    {x : ℝ} (hx : (x:ℂ)∉(numbersIntervalSystem n L h hh hstart hfinish hrange harc).supp) :
    DifferentiableAt ℂ (reflectedField (physicalTheta A n.data.ξ n.data.η n.J
      (Band.continuedPotential n.toNumbersAlgebra.phase))) (x:ℂ) := by
  apply numbersCollection_axis n A ha hJ hup (K:=(numbersIntervalSystem n L h hh hstart hfinish hrange harc).supp) ?_ ?_ hx
  · intro q hq
    exact Or.inr ⟨q,hq,rfl⟩
  · intro iv hi z hz
    exact Or.inl (mem_iUnion.mpr ⟨⟨iv,hi⟩,by change z∈(L ⟨iv,hi⟩).range; rw [heq]; exact hz⟩)
#print axioms numbersIntervalSystem_axis
end CatalanCore.Uniform.Decay.Machine.LownerSheet

