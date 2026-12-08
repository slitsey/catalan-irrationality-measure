module
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Common
public import CatalanCore.Uniform.Root.ClassDRow10Generic.UnitsA1
public import CatalanCore.Uniform.Root.ClassDRow10Generic.UnitsA2
public import CatalanCore.Uniform.Root.ClassDRow10Generic.UnitsA3
public import CatalanCore.Uniform.Root.ClassDRow10Generic.UnitsA4
import all CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Encode
import all CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Read
import all CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Frame
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaBlock
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmSimple
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineJointRead
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffinePoly
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherLaw
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Machine.SparseCompile
import all CatalanCore.Uniform.Content.Machine.SparseIntegrate
import all CatalanCore.Uniform.Content.Machine.TailEmit
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR Content.Generic.UR.PlaneSymbolic
open Content.Generic.UR.GuardedDensity
def R10A1Value : ClosedExpr := ⟨(Rat.divInt ((raw_ints% [-26766480892075663890374393]).headD 0) ((raw_ints% [7454973230755896521195520]).headD 0)),[],[],[],[]⟩

def classDRow10GenericValue : ClosedExpr := R10A1Value
theorem R10A1_value : planeGenericValue (trigammaFifthsAffinePlane 1) = some classDRow10GenericValue := by
  have h := planeGenericValue_of_unitValues (trigammaFifthsAffinePlane 1) (planeModes_single (trigammaFifthsAffinePlane 1) (by decide +kernel)) [1,3,7,9]
    (by decide +kernel) (by decide +kernel) (by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [R10A1_u1_terms]; rfl
    · rw [R10A1_u3_terms]; rfl
    · rw [R10A1_u7_terms]; rfl
    · rw [R10A1_u9_terms]; rfl
    )
    [R10A1U1Value,R10A1U3Value,R10A1U7Value,R10A1U9Value] (.cons R10A1_u1_unit (.cons R10A1_u3_unit (.cons R10A1_u7_unit (.cons R10A1_u9_unit .nil))))
  rw [h]
  congr 1
  decide +kernel
#print axioms R10A1_value
theorem R10A2_value : planeGenericValue (trigammaFifthsAffinePlane 2) = some classDRow10GenericValue := by
  have h := planeGenericValue_of_unitValues (trigammaFifthsAffinePlane 2) (planeModes_single (trigammaFifthsAffinePlane 2) (by decide +kernel)) [1,3,7,9]
    (by decide +kernel) (by decide +kernel) (by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [R10A2_u1_terms]; rfl
    · rw [R10A2_u3_terms]; rfl
    · rw [R10A2_u7_terms]; rfl
    · rw [R10A2_u9_terms]; rfl
    )
    [R10A2U1Value,R10A2U3Value,R10A2U7Value,R10A2U9Value] (.cons R10A2_u1_unit (.cons R10A2_u3_unit (.cons R10A2_u7_unit (.cons R10A2_u9_unit .nil))))
  rw [h]
  congr 1
  decide +kernel
#print axioms R10A2_value
theorem R10A3_value : planeGenericValue (trigammaFifthsAffinePlane 3) = some classDRow10GenericValue := by
  have h := planeGenericValue_of_unitValues (trigammaFifthsAffinePlane 3) (planeModes_single (trigammaFifthsAffinePlane 3) (by decide +kernel)) [1,3,7,9]
    (by decide +kernel) (by decide +kernel) (by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [R10A3_u1_terms]; rfl
    · rw [R10A3_u3_terms]; rfl
    · rw [R10A3_u7_terms]; rfl
    · rw [R10A3_u9_terms]; rfl
    )
    [R10A3U1Value,R10A3U3Value,R10A3U7Value,R10A3U9Value] (.cons R10A3_u1_unit (.cons R10A3_u3_unit (.cons R10A3_u7_unit (.cons R10A3_u9_unit .nil))))
  rw [h]
  congr 1
  decide +kernel
#print axioms R10A3_value
theorem R10A4_value : planeGenericValue (trigammaFifthsAffinePlane 4) = some classDRow10GenericValue := by
  have h := planeGenericValue_of_unitValues (trigammaFifthsAffinePlane 4) (planeModes_single (trigammaFifthsAffinePlane 4) (by decide +kernel)) [1,3,7,9]
    (by decide +kernel) (by decide +kernel) (by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [R10A4_u1_terms]; rfl
    · rw [R10A4_u3_terms]; rfl
    · rw [R10A4_u7_terms]; rfl
    · rw [R10A4_u9_terms]; rfl
    )
    [R10A4U1Value,R10A4U3Value,R10A4U7Value,R10A4U9Value] (.cons R10A4_u1_unit (.cons R10A4_u3_unit (.cons R10A4_u7_unit (.cons R10A4_u9_unit .nil))))
  rw [h]
  congr 1
  decide +kernel
#print axioms R10A4_value
theorem classDRow10_genericValue (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) :
    planeGenericValue (trigammaFifthsAffinePlane a) = some classDRow10GenericValue := by
  interval_cases a
  · exact R10A1_value
  · exact R10A2_value
  · exact R10A3_value
  · exact R10A4_value
#print axioms classDRow10_genericValue
end CatalanCore.Uniform.ClassD
