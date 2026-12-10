module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyBox
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ConstantParts

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve

theorem exists_family_parameter_values (t : NodeParameter) :
    ∃ η : Fin 8 → ℝ, (∀ i, |η i|≤1) ∧
      ∀ z : ℂ,
        (parameterFunctions unitBases unitCentre familyDelta).v0 η z=((familyData t).v 0:ℂ) ∧
        (parameterFunctions unitBases unitCentre familyDelta).v1 η z=((familyData t).v 1:ℂ) ∧
        (parameterFunctions unitBases unitCentre familyDelta).v2 η z=((familyData t).v 2:ℂ) ∧
        (parameterFunctions unitBases unitCentre familyDelta).v3 η z=((familyData t).v 3:ℂ) ∧
        (parameterFunctions unitBases unitCentre familyDelta).w η z=(familyData t).w ∧
        (parameterFunctions unitBases unitCentre familyDelta).yw η z=(familyData t).yw := by
  obtain ⟨η,hη,hvalues⟩ := exists_family_box_coordinates t
  have h0 := hvalues 0
  have h1 := hvalues 1
  have h2 := hvalues 2
  have h3 := hvalues 3
  have h4 := hvalues 4
  have h5 := hvalues 5
  have h6 := hvalues 6
  have h7 := hvalues 7
  simp [familyCoordinate,boxCentre,boxRadius,loopIndex] at h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨η,hη,?_⟩
  intro z
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Complex.ext
  all_goals simp [parameterFunctions,constantValue_re,constantValue_im,Powers.value,unitBases,
    Complex.mul_re,Complex.mul_im,familyData,dataOfCoordinates]
  all_goals first
    | linear_combination -h0
    | linear_combination -h1
    | linear_combination -h2
    | linear_combination -h3
    | linear_combination -h4
    | linear_combination -h5
    | linear_combination -h6
    | linear_combination -h7

#print axioms exists_family_parameter_values
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
