module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.RootModel
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.FamilyNewton
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.FamilyModels
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PointwiseProgram
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct Continuation
open Set

noncomputable def rateResidualJet (i : Fin 9) : Jet :=
  (Arithmetic.rootValues 4 unitBases 2048 unitScale Arithmetic.Representative.normalized
    Arithmetic.Representative.parameters (ratePathSheet i) (rateUnitAnchor i) rateUnitHeight
    (ratePathPower i) (rateUnitInput i) (rateUnitInverse i)).residual

noncomputable def rateResidualFunction (i : Fin 9) : (Fin 4 → ℝ) → ℂ → ℂ :=
  (Source.chartTerms (parameterOperations 4 unitBases) rateNormalizedFunctions rateParameterFunctions
    (ratePathSheet i) (fun _ _ => (ratePathAnchor i:ℂ)) (fun _ _ => (5/4:ℂ))
    (ratePathPower i) (fun _ => chartInput unitBases (rateUnitInput i))
    (fun _ => chartInput unitBases (rateUnitInverse i))).getD 0 (fun _ _ => 0)

noncomputable def rateResidualCurve (i : Fin 9) (η : Fin 4 → ℝ) (s : ℝ) : ℂ :=
  (Source.chartTerms (scalarOperations unitBases ((s-1/2:ℝ):ℂ))
    (algebraicNormalized CatalanCore.GNV.g239) (List.ofFn (fun j => rateParameterFunction j η 0))
    (ratePathSheet i) (ratePathAnchor i:ℂ) (5/4:ℂ) (ratePathPower i)
    (inputFunction (rateUnitInput i) s) (inputFunction (rateUnitInverse i) s)).getD 0 0

theorem rateResidual_model (i : Fin 9) : Nonempty
    ((rateResidualJet i).Realizes 4 unitBases 2048 unitScale (rateResidualFunction i)) := by
  obtain ⟨hU,hJ⟩ := unitCheck_valid (rateUnit_checked i)
  have hm := family_chart_models (ratePathSheet i) (rateUnitAnchor i) rateUnitHeight _ _
    (rateUnitAnchor_realizes i) rateUnitHeight_realizes (ratePathPower i) _ _ hU hJ
  cases hm with
  | cons hh _ => exact hh

theorem rateResidual_coordinate (i : Fin 9) (η : Fin 4 → ℝ) (s : ℝ) (z : ℂ)
    (hz : ‖z‖=1) (hcoord : (z+z⁻¹)/4=((s-1/2:ℝ):ℂ)) :
    rateResidualFunction i η z=rateResidualCurve i η s := by
  obtain ⟨hU,hJ⟩ := unitCheck_valid (rateUnit_checked i)
  have H := parameterOperations_evaluate 4 unitBases η z
  rw [hcoord] at H
  have hv : List.Forall₂ (fun f c => f η z=c) rateParameterFunctions
      (List.ofFn (fun j => rateParameterFunction j η 0)) := by
    change List.Forall₂ _ (List.ofFn rateParameterFunction) _
    exact .cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))
  have he := Source.chartTerms_rel H (d:=rateNormalizedFunctions)
    (e:=algebraicNormalized CatalanCore.GNV.g239)
    (anchor:=fun _ _ => (ratePathAnchor i:ℂ)) (height:=fun _ _ => (5/4:ℂ))
    (anchor':=(ratePathAnchor i:ℂ)) (height':=(5/4:ℂ))
    (U:=fun _ => chartInput unitBases (rateUnitInput i))
    (J:=fun _ => chartInput unitBases (rateUnitInverse i))
    (U':=inputFunction (rateUnitInput i) s) (J':=inputFunction (rateUnitInverse i) s)
    rfl rfl rfl rfl rfl hv rfl rfl
    (chartInput_coordinate _ hU (rateUnit_bits i).1 s z hz hcoord)
    (chartInput_coordinate _ hJ (rateUnit_bits i).2 s z hz hcoord) (ratePathSheet i) (ratePathPower i)
  cases he with
  | cons hh _ => exact hh

theorem rateResidualCurve_continuous (i : Fin 9) (η : Fin 4 → ℝ) :
    Continuous (rateResidualCurve i η) := by
  let o := pointwiseOperations unitBases (fun s : ℝ => ((s-1/2:ℝ):ℂ))
  let vs := List.ofFn (fun j : Fin 4 => fun _ : ℝ => rateParameterFunction j η 0)
  let fs := Source.chartTerms o (constantNormalized (algebraicNormalized CatalanCore.GNV.g239))
    vs (ratePathSheet i) (fun _ => (ratePathAnchor i:ℂ)) (fun _ => (5/4:ℂ))
    (ratePathPower i) (inputFunction (rateUnitInput i)) (inputFunction (rateUnitInverse i))
  have H := continuous_pointwiseOperations unitBases (fun s : ℝ => ((s-1/2:ℝ):ℂ)) (by fun_prop)
  have hv : List.Forall₂ (fun f _ => Continuous f) vs [(),(),(),()] := by
    exact .cons continuous_const (.cons continuous_const (.cons continuous_const (.cons continuous_const .nil)))
  have hU : Continuous (inputFunction (rateUnitInput i)) :=
    (Packed.kernelFunction_continuous _ 0 1).div_const _
  have hJ : Continuous (inputFunction (rateUnitInverse i)) :=
    (Packed.kernelFunction_continuous _ 0 1).div_const _
  have hc := Source.chartTerms_rel H
    (d:=constantNormalized (algebraicNormalized CatalanCore.GNV.g239))
    (e:=(⟨(),(),(),(),()⟩ : NormalizedData Unit)) (anchor':=()) (height':=()) (U':=()) (J':=())
    (anchor:=fun _ : ℝ => (ratePathAnchor i:ℂ)) (height:=fun _ : ℝ => (5/4:ℂ))
    continuous_const continuous_const continuous_const
    continuous_const continuous_const hv continuous_const continuous_const hU hJ
    (ratePathSheet i) (ratePathPower i)
  have he (s : ℝ) := Source.chartTerms_rel
    (pointwiseOperations_evaluate unitBases (fun s : ℝ => ((s-1/2:ℝ):ℂ)) s)
    (d:=constantNormalized (algebraicNormalized CatalanCore.GNV.g239))
    (e:=algebraicNormalized CatalanCore.GNV.g239)
    (anchor:=fun _ => (ratePathAnchor i:ℂ)) (height:=fun _ => (5/4:ℂ))
    (anchor':=(ratePathAnchor i:ℂ)) (height':=(5/4:ℂ))
    (U:=inputFunction (rateUnitInput i)) (J:=inputFunction (rateUnitInverse i))
    (U':=inputFunction (rateUnitInput i) s) (J':=inputFunction (rateUnitInverse i) s)
    rfl rfl rfl rfl rfl
    (show List.Forall₂ (fun f c => f s=c) vs (List.ofFn (fun j => rateParameterFunction j η 0)) from
      .cons rfl (.cons rfl (.cons rfl (.cons rfl .nil))))
    rfl rfl rfl rfl (ratePathSheet i) (ratePathPower i)
  have hf : rateResidualCurve i η=fs.getD 0 (fun _ => 0) := by
    funext s
    have hh := he s
    cases hh with
    | cons h _ => exact h.symm
  rw [hf]
  cases hc with
  | cons hh _ => exact hh

theorem rateResidualCurve_family (t : NodeParameter) (i : Fin 9) (s : ℝ) :
    rateResidualCurve i (rateFamilyCoordinates t) s=
      inputFunction (rateUnitInverse i) s*
        chartTaylor (familyData t) (ratePathSheet i) (ratePathAnchor i) (5/4)
          (ratePathPower i) (rateUnitInput i) s 0 := by
  have hv : (List.ofFn (fun j : Fin 4 => rateParameterFunction j (rateFamilyCoordinates t) 0))=
      [( (familyData t).v 0:ℂ),((familyData t).v 1:ℂ),((familyData t).v 2:ℂ),((familyData t).v 3:ℂ)] := by
    simp only [List.ofFn_succ,List.ofFn_zero,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
      show Fin.succ (2:Fin 3)=(3:Fin 4) from rfl,rateParameterFunction_family]
  dsimp only [rateResidualCurve]
  rw [hv]
  simp only [Source.chartTerms,List.getD_cons_zero,chartTaylor,chartCoefficients,
    scalar_integer,Int.cast_zero,Complex.ofReal_div,Complex.ofReal_ofNat]
  rfl

#print axioms rateResidual_model
#print axioms rateResidual_coordinate
#print axioms rateResidualCurve_continuous
#print axioms rateResidualCurve_family
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
