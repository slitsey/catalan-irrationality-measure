module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightIntegrandModels
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightCorrectedCoordinate
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.JoinedHalfIntegral
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

noncomputable def heightLeftValue (t : NodeParameter) (s : ℝ) : ℂ :=
  ((familyData t).yw+((s-1/2 : ℝ) : ℂ)*heightCorrectedValue true heightZeroInput t s-
    heightCorrectedValue false heightTwoInput t s)*nodePathDerivative (-2) (1/2) (familyData t).w s

noncomputable def heightRightValue (t : NodeParameter) (s : ℝ) : ℂ :=
  ((familyData t).yw+((s-1/2 : ℝ) : ℂ)*heightCorrectedValue true heightThreeInput t s-
    heightCorrectedValue false heightTwoInput t s)*nodePathDerivative (-2) (1/2) (familyData t).w s

theorem height_values_continuous (t : NodeParameter) :
    Continuous (heightLeftValue t) ∧ Continuous (heightRightValue t) := by
  have hcoord : Continuous (fun s : ℝ => ((s-1/2 : ℝ) : ℂ)) := by fun_prop
  have hd : Continuous (nodePathDerivative (-2) (1/2) (familyData t).w) := by
    unfold nodePathDerivative
    fun_prop
  constructor
  · exact ((continuous_const.add (hcoord.mul (heightCorrectedValue_continuous true heightZeroInput t))).sub
      (heightCorrectedValue_continuous false heightTwoInput t)).mul hd
  · exact ((continuous_const.add (hcoord.mul (heightCorrectedValue_continuous true heightThreeInput t))).sub
      (heightCorrectedValue_continuous false heightTwoInput t)).mul hd

theorem height_integrand_coordinate (t : NodeParameter) (η : Fin 8 → ℝ)
    (hv : ∀ z : ℂ,heightParameterFunctions.v0 η z=((familyData t).v 0 : ℂ) ∧
      heightParameterFunctions.v1 η z=((familyData t).v 1 : ℂ) ∧
      heightParameterFunctions.v2 η z=((familyData t).v 2 : ℂ) ∧
      heightParameterFunctions.v3 η z=((familyData t).v 3 : ℂ) ∧
      heightParameterFunctions.w η z=(familyData t).w ∧ heightParameterFunctions.yw η z=(familyData t).yw)
    (s : ℝ) (z : ℂ) (hz : ‖z‖=1) (he : (s : ℂ)=1/2+(z+z⁻¹)/4) :
    heightLeftFunction η z=heightLeftValue t s ∧ heightRightFunction η z=heightRightValue t s := by
  have hcoord : (z+z⁻¹)/4=((s-1/2 : ℝ) : ℂ) := by push_cast; linear_combination -he
  obtain ⟨hv0,hv1,hv2,hv3,hw,hy⟩ := hv z
  have hc0 := quadraticRootPrepare_facts height_joint_facts.1
  have hc2 := quadraticRootPrepare_facts height_joint_facts.2.1
  have hc3 := quadraticRootPrepare_facts height_joint_facts.2.2.1
  have h0 := height_corrected_function_coordinate true heightZeroInput hc0.1 hc0.2.1
    hc0.2.2.1 hc0.2.2.2.1 t η z s hz hcoord hv0 hv1 hv2 hv3 hw hy
  have h2 := height_corrected_function_coordinate false heightTwoInput hc2.1 hc2.2.1
    hc2.2.2.1 hc2.2.2.2.1 t η z s hz hcoord hv0 hv1 hv2 hv3 hw hy
  have h3 := height_corrected_function_coordinate true heightThreeInput hc3.1 hc3.2.1
    hc3.2.2.1 hc3.2.2.2.1 t η z s hz hcoord hv0 hv1 hv2 hv3 hw hy
  have hd := height_derivative_function_coordinate t η z s hcoord hw
  constructor
  · simp only [heightLeftFunction,heightLeftValue,hy,hcoord,h0,h2,hd]
  · simp only [heightRightFunction,heightRightValue,hy,hcoord,h3,h2,hd]

theorem height_corrected_joint_integral (t : NodeParameter) :
    (∫ s in (0 : ℝ)..(1/2),(heightLeftValue t s).re)+
      (∫ s in (1/2 : ℝ)..1,(heightRightValue t s).re) ≤
      (joinedHalfUpper unitBases 2048 unitScale heightLeftJet heightRightJet : ℝ)/(unitScale : ℝ) := by
  obtain ⟨η,hη,hv⟩ := exists_height_parameter_values t
  obtain ⟨⟨hL⟩,⟨hR⟩⟩ := height_integrand_models
  exact joined_half_integral_bound hL hR (by decide) (by decide) (by decide) unitScale_pos unitScale_pos
    height_joint_facts.2.2.2.1 height_joint_facts.2.2.2.2.1 η hη
    (heightLeftValue t) (heightRightValue t) (height_values_continuous t).1.continuousOn
    (height_values_continuous t).2.continuousOn
    (fun s _ z hz he => (height_integrand_coordinate t η hv s z hz he).1)
    (fun s _ z hz he => (height_integrand_coordinate t η hv s z hz he).2)

theorem height_path_derivative_bound (t : NodeParameter) (s : ℝ) (hs : s∈Icc (0 : ℝ) 1) :
    ‖nodePathDerivative (-2) (1/2) (familyData t).w s‖≤
      (jetTotalBound heightDerivativeJet : ℝ)/(unitScale : ℝ) := by
  obtain ⟨η,hη,hv⟩ := exists_height_parameter_values t
  obtain ⟨z,hz,hcoord⟩ := exists_path_coordinate s hs
  obtain ⟨hd⟩ := height_derivative_model
  have hh := jetTotalBound_sound hd η hη z hz
  rw [height_derivative_function_coordinate t η z s hcoord (hv z).2.2.2.2.1] at hh
  exact hh

#print axioms height_corrected_joint_integral
#print axioms height_path_derivative_bound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
