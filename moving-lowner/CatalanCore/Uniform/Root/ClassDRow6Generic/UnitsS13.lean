module
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Common
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Phase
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
def R6S13U1Value : ClosedExpr := ⟨(Rat.divInt ((raw_ints% [-8793960978864871]).headD 0) ((raw_ints% [2225731815014400]).headD 0)),[],[],[],[]⟩
def R6S13U5Value : ClosedExpr := ⟨(Rat.divInt ((raw_ints% [-861565391149]).headD 0) ((raw_ints% [288161169408]).headD 0)),[],[],[],[]⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem R6S13_u1_unit :
    (planeGenericTemplate (chiThreeAffinePlane (1/3)) 1).integrateSparse (translatedWindow ((chiThreeAffinePlane (1/3))).skeleton) = some R6S13U1Value := by
  rw [planeGenericTemplate_of_terms (chiThreeAffinePlane (1/3)) (planeModes_single (chiThreeAffinePlane (1/3)) (by decide +kernel)) 1 _ R6S13_u1_terms]
  decide +kernel
#print axioms R6S13_u1_unit
set_option profiler true in
set_option profiler.threshold 1 in
theorem R6S13_u5_unit :
    (planeGenericTemplate (chiThreeAffinePlane (1/3)) 5).integrateSparse (translatedWindow ((chiThreeAffinePlane (1/3))).skeleton) = some R6S13U5Value := by
  rw [planeGenericTemplate_of_terms (chiThreeAffinePlane (1/3)) (planeModes_single (chiThreeAffinePlane (1/3)) (by decide +kernel)) 5 _ R6S13_u5_terms]
  decide +kernel
#print axioms R6S13_u5_unit
end CatalanCore.Uniform.ClassD
