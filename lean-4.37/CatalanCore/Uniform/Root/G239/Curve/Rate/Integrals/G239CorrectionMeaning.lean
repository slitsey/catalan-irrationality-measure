module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.CorrectionTerms
public import CatalanCore.Uniform.Root.G239.Curve.Loop.G239RootMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyParameterMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.InputMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarProgram

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct

noncomputable def correctionFunctions (input : RootInput) :
    List ((Fin 8 → ℝ) → ℂ → ℂ) :=
  let p := parameterFunctions unitBases unitCentre familyDelta
  correctionTerms (parameterOperations 8 unitBases) normalizedFunctions
    p.v0 p.v1 p.v2 p.v3 p.w p.yw
    (fun _ z => circleInput input.approximation z) (fun _ z => circleInput input.inverse z)
    input.transformed

 theorem correctionJets_meaning (input : RootInput)
    (hU : input.approximation.valid=true) (hJ : input.inverse.valid=true) :
    List.Forall₂ (fun p f => Nonempty (p.Realizes 8 unitBases 2048 unitScale f))
      (correctionJets unitBases 2048 unitScale unitNormalized familyParameterJets input)
      (correctionFunctions input) := by
  have ha : 0<unitBases.a := by decide
  have hb : 0<unitBases.b := by decide
  have hc : 0<unitBases.c := by decide
  have hd : 0<unitBases.d := unitScale_pos
  let H := jetOperations_relates 8 unitBases 2048 unitScale ha hb hc hd rfl unitScale_pos
  obtain ⟨_,_,_,_,hw,hy⟩ := parameterJets_meaning unitBases 2048 unitScale unitCentre familyDelta
    ha hb hc hd unitScale_pos
  have hu : Realizes unitBases 2048 (Poly.input 2048 input.approximation ⟨1,0,0,1⟩)
      (circleInput input.approximation) := by
    refine (realizes_input unitBases 2048 input.approximation ⟨1,0,0,1⟩ (by decide) hU).congr ?_
    intro z hz
    simp [circleInput,Powers.value,unitBases]
  have hUJet : Nonempty ((Jet.constant 8 unitBases unitScale
      (Poly.input 2048 input.approximation ⟨1,0,0,1⟩)).Realizes 8 unitBases 2048 unitScale
        (fun _ z => circleInput input.approximation z)) :=
    ⟨Jet.Realizes.constant 8 hu (Powers.value_pos unitBases _ ha hb hc hd) unitScale_pos⟩
  exact correctionTerms_relates H input.transformed (rootJets_meaning input hU hJ) hw hy hUJet

noncomputable def familyCorrectionTerms (t : NodeParameter) (input : RootInput) (s : ℝ) : List ℂ :=
  let d := familyData t
  correctionTerms (scalarOperations unitBases ((s-1/2:ℝ):ℂ))
    (algebraicNormalized CatalanCore.GNV.g239)
    (d.v 0) (d.v 1) (d.v 2) (d.v 3) d.w d.yw
    (inputFunction input.approximation s) (inputFunction input.inverse s) input.transformed

 theorem list_evaluate_eq {A B : Type*} (ev : A → B) {xs : List A} {ys : List B}
    (h : List.Forall₂ (fun f c => ev f=c) xs ys) : xs.map ev=ys := by
  induction h with
  | nil => rfl
  | cons h ht ih => simp only [List.map_cons,h,ih]

 theorem correctionFunctions_coordinate (t : NodeParameter) (input : RootInput)
    (hU : input.approximation.valid=true) (hJ : input.inverse.valid=true)
    (hbitsU : input.approximation.bits=0) (hbitsJ : input.inverse.bits=0)
    (η : Fin 8 → ℝ)
    (hvalues : ∀ z : ℂ,
      (parameterFunctions unitBases unitCentre familyDelta).v0 η z=((familyData t).v 0:ℂ) ∧
      (parameterFunctions unitBases unitCentre familyDelta).v1 η z=((familyData t).v 1:ℂ) ∧
      (parameterFunctions unitBases unitCentre familyDelta).v2 η z=((familyData t).v 2:ℂ) ∧
      (parameterFunctions unitBases unitCentre familyDelta).v3 η z=((familyData t).v 3:ℂ) ∧
      (parameterFunctions unitBases unitCentre familyDelta).w η z=(familyData t).w ∧
      (parameterFunctions unitBases unitCentre familyDelta).yw η z=(familyData t).yw)
    (s : ℝ) (z : ℂ) (hz : ‖z‖=1) (he : (s:ℂ)=1/2+(z+z⁻¹)/4) :
    (correctionFunctions input).map (fun f => f η z)=familyCorrectionTerms t input s := by
  have hcoord : (z+z⁻¹)/4=((s-1/2:ℝ):ℂ) := by
    push_cast
    linear_combination -he
  have H := parameterOperations_evaluate 8 unitBases η z
  rw [hcoord] at H
  obtain ⟨hv0,hv1,hv2,hv3,hw,hy⟩ := hvalues z
  have hUval := circleInput_coordinate input.approximation hU hbitsU s z hz hcoord
  have hJval := circleInput_coordinate input.inverse hJ hbitsJ s z hz hcoord
  have hroot := H.rootTerms (d:=normalizedFunctions) (e:=algebraicNormalized CatalanCore.GNV.g239)
    (a0:=(parameterFunctions unitBases unitCentre familyDelta).v0)
    (a1:=(parameterFunctions unitBases unitCentre familyDelta).v1)
    (a2:=(parameterFunctions unitBases unitCentre familyDelta).v2)
    (a3:=(parameterFunctions unitBases unitCentre familyDelta).v3)
    (w:=(parameterFunctions unitBases unitCentre familyDelta).w)
    (yw:=(parameterFunctions unitBases unitCentre familyDelta).yw)
    (b0:=((familyData t).v 0:ℂ)) (b1:=((familyData t).v 1:ℂ))
    (b2:=((familyData t).v 2:ℂ)) (b3:=((familyData t).v 3:ℂ))
    (z:=(familyData t).w) (zw:=(familyData t).yw)
    (U:=fun (_ : Fin 8 → ℝ) z => circleInput input.approximation z)
    (J:=fun (_ : Fin 8 → ℝ) z => circleInput input.inverse z)
    (V:=inputFunction input.approximation s) (K:=inputFunction input.inverse s)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    hv0 hv1 hv2 hv3 hw hy hUval hJval input.transformed
  have hcor := correctionTerms_relates H input.transformed hroot hw hy hUval
  exact list_evaluate_eq (fun (f : (Fin 8 → ℝ) → ℂ → ℂ) => f η z) hcor

#print axioms correctionJets_meaning
#print axioms correctionFunctions_coordinate
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals



