module
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Common
public import CatalanCore.Uniform.Root.ClassDRow6Generic.TermsU1
public import CatalanCore.Uniform.Root.ClassDRow6Generic.TermsU5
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
theorem R6S13_u1_terms : planeGenericClassTerms (planeCls (chiThreeAffinePlane (1/3)) 1) = some R6U1Terms := R6U1_classTerms
theorem R6S13_u5_terms : planeGenericClassTerms (planeCls (chiThreeAffinePlane (1/3)) 5) = some R6U5Terms := R6U5_classTerms
theorem R6S23_u1_phase : (planeCls (chiThreeAffinePlane (2/3)) 1).unitInputs = (planeCls (chiThreeAffinePlane (1/3)) 5).unitInputs := by decide +kernel
theorem R6S23_u1_terms : planeGenericClassTerms (planeCls (chiThreeAffinePlane (2/3)) 1) = some R6U5Terms := by
  rw [planeGenericClassTerms_eq_of_unitInputs _ _ R6S23_u1_phase]
  exact R6U5_classTerms
theorem R6S23_u5_phase : (planeCls (chiThreeAffinePlane (2/3)) 5).unitInputs = (planeCls (chiThreeAffinePlane (1/3)) 1).unitInputs := by decide +kernel
theorem R6S23_u5_terms : planeGenericClassTerms (planeCls (chiThreeAffinePlane (2/3)) 5) = some R6U1Terms := by
  rw [planeGenericClassTerms_eq_of_unitInputs _ _ R6S23_u5_phase]
  exact R6U1_classTerms
end CatalanCore.Uniform.ClassD
