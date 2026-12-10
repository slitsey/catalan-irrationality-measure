module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.PathRootExistence
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PathPhysical
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootChecks

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve
open Set

theorem exists_path_root (input : RootInput)
    (hcheck : rootCheck unitBases 2048 unitScale unitNormalized familyParameterJets input=true)
    (hbitsU : input.approximation.bits=0) (hbitsJ : input.inverse.bits=0) (t : NodeParameter) :
    ∃ v : Icc (0:ℝ) 1 → ℂ, Continuous v ∧ ∀ s : Icc (0:ℝ) 1,
      ‖v s-inputFunction input.approximation s.val‖<1/(input.radiusDenominator:ℝ) ∧
      (familyData t).G (if input.transformed then (familyData t).yw+((s.val-1/2:ℝ):ℂ)*v s else v s)
        (cubicPath (familyData t).w s.val)=0 ∧
      ∀ y : ℂ, ‖y-inputFunction input.approximation s.val‖≤1/(input.radiusDenominator:ℝ) →
        Program.horner (scalarOperations unitBases ((s.val-1/2:ℝ):ℂ)) y
          (pathRootCoefficients input (familyData t) s.val)=0 → y=v s := by
  obtain ⟨e,he,hsize,hroot⟩ := pathRoot_correction_strict input hcheck hbitsU hbitsJ t
  have hU : Continuous (fun s : Icc (0:ℝ) 1 => inputFunction input.approximation s.val) :=
    (inputFunction_continuous input.approximation).comp continuous_subtype_val
  refine ⟨fun s => inputFunction input.approximation s.val+e s,hU.add he,?_⟩
  intro s
  refine ⟨?_,?_,?_⟩
  · rw [show inputFunction input.approximation s.val+e s-inputFunction input.approximation s.val=e s by ring]
    exact hsize s
  · rw [pathRoot_physical_identity input (familyData t) (familyData_nodes t) s.val
      (inputFunction input.approximation s.val+e s),(hroot s).1,mul_zero]
  · exact (hroot s).2

theorem family_zero_root (t : NodeParameter) :
    ∃ u : Icc (0:ℝ) 1 → ℂ, Continuous u ∧ ∀ s : Icc (0:ℝ) 1,
      ‖u s-zeroApprox s.val‖<1/1000 ∧
      (familyData t).G ((familyData t).yw+((s.val-1/2:ℝ):ℂ)*u s) (cubicPath (familyData t).w s.val)=0 := by
  obtain ⟨u,hu,hroot⟩ := exists_path_root zeroRoot zeroRoot_checked rfl rfl t
  refine ⟨u,hu,fun s => ?_⟩
  exact ⟨(hroot s).1,(hroot s).2.1⟩

theorem family_one_root (t : NodeParameter) :
    ∃ y : Icc (0:ℝ) 1 → ℂ, Continuous y ∧ ∀ s : Icc (0:ℝ) 1,
      ‖y s-oneApprox s.val‖<1/10000 ∧
      (familyData t).G (y s) (cubicPath (familyData t).w s.val)=0 := by
  obtain ⟨u,hu,hroot⟩ := exists_path_root oneRoot oneRoot_checked rfl rfl t
  refine ⟨u,hu,fun s => ?_⟩
  exact ⟨(hroot s).1,(hroot s).2.1⟩

theorem family_three_root (t : NodeParameter) :
    ∃ u : Icc (0:ℝ) 1 → ℂ, Continuous u ∧ ∀ s : Icc (0:ℝ) 1,
      ‖u s-threeApprox s.val‖<1/1000 ∧
      (familyData t).G ((familyData t).yw+((s.val-1/2:ℝ):ℂ)*u s) (cubicPath (familyData t).w s.val)=0 := by
  obtain ⟨u,hu,hroot⟩ := exists_path_root threeRoot threeRoot_checked rfl rfl t
  refine ⟨u,hu,fun s => ?_⟩
  exact ⟨(hroot s).1,(hroot s).2.1⟩

#print axioms family_zero_root
#print axioms family_one_root
#print axioms family_three_root
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
