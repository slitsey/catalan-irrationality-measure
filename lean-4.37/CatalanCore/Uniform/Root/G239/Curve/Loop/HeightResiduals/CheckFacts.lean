module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightTermRelation
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootCheckFacts

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals
open CatalanCore.Uniform.Decay.Machine.Direct

 def heightJets (bases : Powers) (width scale n : ℕ) (w yw : Jet)
    (u0 u1 u3 q0 q1 : Kernel.Poly) : List Jet :=
  let C := Jet.constant 8 bases scale
  let load := fun p => C (Poly.input width p ⟨1,0,0,1⟩)
  heightTerms (Jet.operations 8 bases width scale) n w yw (load u0) (load u1) (load u3)
    (load q0) (load q1) (C (realDerivative width q0).1) (C (realDerivative width q1).1)

 theorem heightCheck_conditions {bases : Powers} {width scale n bound0 bound1 : ℕ} {w yw : Jet}
    {u0 u1 u3 q0 q1 : Kernel.Poly}
    (h : heightDerivativeCheck bases width scale n w yw u0 u1 u3 q0 q1 bound0 bound1=true) :
    let ts := heightJets bases width scale n w yw u0 u1 u3 q0 q1
    let t := rootTerm bases scale ts
    u0.valid=true ∧ u1.valid=true ∧ u3.valid=true ∧ q0.valid=true ∧ q1.valid=true ∧
      (realDerivative width q0).2=true ∧ (realDerivative width q1).2=true ∧
      q0.packed.2=Kernel.offset q0.width q0.depth ∧ q1.packed.2=Kernel.offset q1.width q1.depth ∧
      (t 0).fineCheck width=true ∧ (t 1).fineCheck width=true ∧
      (t 0).realFineBound bases width scale≤bound0*scale ∧
      (t 1).realFineBound bases width scale≤bound1*scale := by
  simpa only [heightDerivativeCheck,heightJets,heightTerms,rootTerm,List.getD_cons_zero,
    List.getD_cons_succ,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

#print axioms heightCheck_conditions
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals
