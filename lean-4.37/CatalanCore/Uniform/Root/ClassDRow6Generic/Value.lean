module
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Common
public import CatalanCore.Uniform.Root.ClassDRow6Generic.UnitsS13
public import CatalanCore.Uniform.Root.ClassDRow6Generic.UnitsS23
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
def R6S13Value : ClosedExpr := ⟨(Rat.divInt ((raw_ints% [-50759742035930269]).headD 0) ((raw_ints% [14626237641523200]).headD 0)),[],[],[],[]⟩

def classDRow6GenericValue : ClosedExpr := R6S13Value
theorem R6S13_value : planeGenericValue (chiThreeAffinePlane (1/3)) = some classDRow6GenericValue := by
  have h := planeGenericValue_of_unitValues (chiThreeAffinePlane (1/3)) (planeModes_single (chiThreeAffinePlane (1/3)) (by decide +kernel)) [1,5]
    (by decide +kernel) (by decide +kernel) (by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rw [R6S13_u1_terms]; rfl
    · rw [R6S13_u5_terms]; rfl
    )
    [R6S13U1Value,R6S13U5Value] (.cons R6S13_u1_unit (.cons R6S13_u5_unit .nil))
  rw [h]
  congr 1
  decide +kernel
#print axioms R6S13_value
theorem R6S23_value : planeGenericValue (chiThreeAffinePlane (2/3)) = some classDRow6GenericValue := by
  have h := planeGenericValue_of_unitValues (chiThreeAffinePlane (2/3)) (planeModes_single (chiThreeAffinePlane (2/3)) (by decide +kernel)) [1,5]
    (by decide +kernel) (by decide +kernel) (by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rw [R6S23_u1_terms]; rfl
    · rw [R6S23_u5_terms]; rfl
    )
    [R6S23U1Value,R6S23U5Value] (.cons R6S23_u1_unit (.cons R6S23_u5_unit .nil))
  rw [h]
  congr 1
  decide +kernel
#print axioms R6S23_value
theorem classDRow6_genericValue (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    planeGenericValue (chiThreeAffinePlane s) = some classDRow6GenericValue := by
  rcases hs with rfl | rfl
  · exact R6S13_value
  · exact R6S23_value
#print axioms classDRow6_genericValue
end CatalanCore.Uniform.ClassD
