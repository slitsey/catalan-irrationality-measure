module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightData
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineParameterMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineLoopCoordinates
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ConstantParts

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

noncomputable def heightParameterFunctions : ParameterFunctions 8 :=
  affineParameterFunctions unitBases nodeListCentre heightPhysicalSlopes nodeListDelta ⟨13,13,0,0⟩

theorem exists_height_parameter_values (t : NodeParameter) :
    ∃ η : Fin 8 → ℝ,(∀ i,|η i|≤1) ∧ ∀ z : ℂ,
      heightParameterFunctions.v0 η z=((familyData t).v 0 : ℂ) ∧
      heightParameterFunctions.v1 η z=((familyData t).v 1 : ℂ) ∧
      heightParameterFunctions.v2 η z=((familyData t).v 2 : ℂ) ∧
      heightParameterFunctions.v3 η z=((familyData t).v 3 : ℂ) ∧
      heightParameterFunctions.w η z=(familyData t).w ∧
      heightParameterFunctions.yw η z=(familyData t).yw := by
  obtain ⟨η,hη,hv⟩ := exists_affine_loop_coordinates t
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have h3 := hv 3
  have h4 := hv 4
  have h5 := hv 5
  have h6 := hv 6
  have h7 := hv 7
  simp [familyCoordinate,loopIndex,affineLoopCentre,affineLoopSlope,affineFamilySlope,
    ←unitScale_node] at h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨η,hη,?_⟩
  intro z
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Complex.ext
  all_goals simp [heightParameterFunctions,affineParameterFunctions,affineVariableFunction,
    constantValue_re,constantValue_im,Powers.value,unitBases,Complex.mul_re,Complex.mul_im,
    heightPhysicalSlopes,←unitScale_node,familyData,dataOfCoordinates,inv_pow]
  all_goals
    field_simp at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
    solve
    | linear_combination -h0
    | linear_combination -h1
    | linear_combination -h2
    | linear_combination -h3
    | linear_combination -h4
    | linear_combination -h5
    | linear_combination -h6
    | linear_combination -h7

theorem heightParameterJets_meaning :
    Nonempty (heightParameterJets.v0.Realizes 8 unitBases 2048 unitScale heightParameterFunctions.v0) ∧
    Nonempty (heightParameterJets.v1.Realizes 8 unitBases 2048 unitScale heightParameterFunctions.v1) ∧
    Nonempty (heightParameterJets.v2.Realizes 8 unitBases 2048 unitScale heightParameterFunctions.v2) ∧
    Nonempty (heightParameterJets.v3.Realizes 8 unitBases 2048 unitScale heightParameterFunctions.v3) ∧
    Nonempty (heightParameterJets.w.Realizes 8 unitBases 2048 unitScale heightParameterFunctions.w) ∧
    Nonempty (heightParameterJets.yw.Realizes 8 unitBases 2048 unitScale heightParameterFunctions.yw) := by
  exact affineParameterJets_meaning unitBases 2048 unitScale 32 nodeListCentre heightPhysicalSlopes nodeListDelta
    ⟨13,13,0,0⟩ (by decide) (by decide) (by decide) unitScale_pos rfl unitScale_pos

#print axioms exists_height_parameter_values
#print axioms heightParameterJets_meaning
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
