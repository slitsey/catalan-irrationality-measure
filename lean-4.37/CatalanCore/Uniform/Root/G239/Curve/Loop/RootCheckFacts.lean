module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootTermRelation
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootCheck

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def rootJets (bases : Powers) (width scale : ℕ) (d : Normalized)
    (params : ParameterJets) (input : RootInput) : List Jet :=
  rootTerms (Jet.operations 8 bases width scale) (normalizedJets bases scale d)
    params.v0 params.v1 params.v2 params.v3 params.w params.yw
    (Jet.constant 8 bases scale (Poly.input width input.approximation ⟨1,0,0,1⟩))
    (Jet.constant 8 bases scale (Poly.input width input.inverse ⟨1,0,0,1⟩)) input.transformed

def rootTerm (bases : Powers) (scale : ℕ) (ts : List Jet) (i : ℕ) : Jet :=
  ts.getD i (Jet.constant 8 bases scale (Poly.constant (0,0)))

theorem rootCheck_conditions {bases : Powers} {width scale : ℕ} {d : Normalized}
    {params : ParameterJets} {input : RootInput}
    (h : rootCheck bases width scale d params input=true) :
    let ts := rootJets bases width scale d params input
    let t := rootTerm bases scale ts
    let a := (t 0).fineBound bases width scale
    let b := (t 1).fineBound bases width scale
    let c := (t 2).coarseBound bases width scale
    let dd := (t 3).coarseBound bases width scale
    let e := (t 4).coarseBound bases width scale
    let r := input.radiusDenominator
    let k := input.inverseDenominator
    input.approximation.valid=true ∧ input.inverse.valid=true ∧
      (t 0).fineCheck width=true ∧ (t 1).fineCheck width=true ∧
      (t 2).coarseCheck width=true ∧ (t 3).coarseCheck width=true ∧ (t 4).coarseCheck width=true ∧
      0<scale ∧ 0<r ∧ 1<k ∧ k*b ≤ scale ∧ 2*r*k*a<(k-1)*scale ∧
      2*k*(2*c*r^2+3*dd*r+4*e)≤(k-1)*scale*r^3 := by
  simpa only [rootCheck,rootJets,rootTerms,rootTerm,List.getD_cons_zero,List.getD_cons_succ,
    Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

#print axioms rootCheck_conditions
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
