module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightResiduals.FamilyCoordinate
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightResiduals.JetRealBound

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals
open Set
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.Uniform.Decay.Machine.Direct
open G239

 theorem heightTerm_meaning (n : ℕ) (u0 u1 u3 q0 q1 : Kernel.Poly)
    (h0 : u0.valid=true) (h1 : u1.valid=true) (h3 : u3.valid=true)
    (hq0 : q0.valid=true) (hq1 : q1.valid=true) (hp0 : 0<q0.pole) (hp1 : 0<q1.pole)
    (hd0 : (realDerivative 2048 q0).2=true) (hd1 : (realDerivative 2048 q1).2=true) (i : ℕ) :
    Nonempty ((rootTerm unitBases unitScale
      (heightJets unitBases 2048 unitScale n familyParameterJets.w familyParameterJets.yw u0 u1 u3 q0 q1) i).Realizes
        8 unitBases 2048 unitScale ((heightFunctions n u0 u1 u3 q0 q1).getD i (fun _ _ => 0))) := by
  let H := jetOperations_relates 8 unitBases 2048 unitScale (by decide) (by decide) (by decide)
    unitScale_pos rfl unitScale_pos
  have hzero : Nonempty ((Jet.constant 8 unitBases unitScale (Poly.constant (0,0))).Realizes
      8 unitBases 2048 unitScale (fun _ _ => 0)) :=
    ⟨Jet.Realizes.constant 8 (realizes_zero unitBases 2048)
      (Powers.value_pos unitBases _ (by decide) (by decide) (by decide) unitScale_pos) unitScale_pos⟩
  exact H.getD (heightJets_meaning n u0 u1 u3 q0 q1 h0 h1 h3 hq0 hq1 hp0 hp1 hd0 hd1) hzero i

 theorem heightDerivativeCheck_sound (t : NodeParameter) (n bound0 bound1 : ℕ)
    (u0 u1 u3 q0 q1 : Kernel.Poly)
    (hb0 : u0.bits=0) (hb1 : u1.bits=0) (hb3 : u3.bits=0) (hqb0 : q0.bits=0) (hqb1 : q1.bits=0)
    (hp0 : 0<q0.pole) (hp1 : 0<q1.pole)
    (hcheck : heightDerivativeCheck unitBases 2048 unitScale n familyParameterJets.w familyParameterJets.yw
      u0 u1 u3 q0 q1 bound0 bound1=true) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    |((familyHeightTerms t n u0 u1 u3 q0 q1 s).getD 0 0).re|≤(bound0:ℝ) ∧
      |((familyHeightTerms t n u0 u1 u3 q0 q1 s).getD 1 0).re|≤(bound1:ℝ) := by
  obtain ⟨h0,h1,h3,hq0,hq1,hd0,hd1,_,_,hf0,hf1,hbnd0,hbnd1⟩ := heightCheck_conditions hcheck
  obtain ⟨η,hη,hvalues⟩ := exists_family_parameter_values t
  have hw (z : ℂ) : (parameterFunctions unitBases unitCentre familyDelta).w η z=(familyData t).w :=
    (hvalues z).2.2.2.2.1
  have hy (z : ℂ) : (parameterFunctions unitBases unitCentre familyDelta).yw η z=(familyData t).yw :=
    (hvalues z).2.2.2.2.2
  let ts := heightJets unitBases 2048 unitScale n familyParameterJets.w familyParameterJets.yw u0 u1 u3 q0 q1
  let p := rootTerm unitBases unitScale ts
  have hchecks (i : Fin 2) : (p i.val).fineCheck 2048=true ∧
      (p i.val).realFineBound unitBases 2048 unitScale≤(![bound0,bound1] : Fin 2 → ℕ) i*unitScale := by
    fin_cases i
    · exact ⟨hf0,hbnd0⟩
    · exact ⟨hf1,hbnd1⟩
  have hbound (i : Fin 2) :
      |((familyHeightTerms t n u0 u1 u3 q0 q1 s).getD i.val 0).re|≤
        ((![bound0,bound1] : Fin 2 → ℕ) i:ℝ) := by
    obtain ⟨hm⟩ := heightTerm_meaning n u0 u1 u3 q0 q1 h0 h1 h3 hq0 hq1 hp0 hp1 hd0 hd1 i.val
    have hcoord : ∀ r∈Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖=1 → (r:ℂ)=1/2+(z+z⁻¹)/4 →
        ((heightFunctions n u0 u1 u3 q0 q1).getD i.val (fun _ _ => 0)) η z=
          (familyHeightTerms t n u0 u1 u3 q0 q1 r).getD i.val 0 := by
      intro r hr z hz he
      have hh := congrArg (fun xs : List ℂ => xs.getD i.val 0)
        (heightFunctions_coordinate t n u0 u1 u3 q0 q1 h0 h1 h3 hq0 hq1
          hb0 hb1 hb3 hqb0 hqb1 η hw hy r z hz he)
      exact (List.getD_map (heightFunctions n u0 u1 u3 q0 q1) (fun _ _ => 0)
        (fun (f : (Fin 8 → ℝ) → ℂ → ℂ) => f η z)).symm.trans hh
    have h := jet_realFineBound hm (by decide) (by decide) (by decide) unitScale_pos unitScale_pos
      (hchecks i).1 η hη (fun r => (familyHeightTerms t n u0 u1 u3 q0 q1 r).getD i.val 0) hcoord s hs
    apply h.trans
    have hSR : (0:ℝ)<unitScale := by exact_mod_cast unitScale_pos
    apply (div_le_iff₀ hSR).mpr
    exact_mod_cast (hchecks i).2
  exact ⟨hbound 0,hbound 1⟩

#print axioms heightDerivativeCheck_sound
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals

