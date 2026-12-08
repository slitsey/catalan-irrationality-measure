module
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Common
public import CatalanCore.Uniform.Root.ClassDRow10Generic.TermsU1
public import CatalanCore.Uniform.Root.ClassDRow10Generic.TermsU3
public import CatalanCore.Uniform.Root.ClassDRow10Generic.TermsU7
public import CatalanCore.Uniform.Root.ClassDRow10Generic.TermsU9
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
theorem R10A1_u1_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 1) 1) = some R10U1Terms := R10U1_classTerms
theorem R10A1_u3_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 1) 3) = some R10U3Terms := R10U3_classTerms
theorem R10A1_u7_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 1) 7) = some R10U7Terms := R10U7_classTerms
theorem R10A1_u9_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 1) 9) = some R10U9Terms := R10U9_classTerms
theorem R10A2_u1_phase : (planeCls (trigammaFifthsAffinePlane 2) 1).unitInputs = (planeCls (trigammaFifthsAffinePlane 1) 3).unitInputs := by decide +kernel
theorem R10A2_u1_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 2) 1) = some R10U3Terms := by
  rw [planeGenericClassTerms_eq_of_unitInputs _ _ R10A2_u1_phase]
  exact R10U3_classTerms
theorem R10A2_u3_phase : (planeCls (trigammaFifthsAffinePlane 2) 3).unitInputs = (planeCls (trigammaFifthsAffinePlane 1) 9).unitInputs := by decide +kernel
theorem R10A2_u3_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 2) 3) = some R10U9Terms := by
  rw [planeGenericClassTerms_eq_of_unitInputs _ _ R10A2_u3_phase]
  exact R10U9_classTerms
theorem R10A2_u7_phase : (planeCls (trigammaFifthsAffinePlane 2) 7).unitInputs = (planeCls (trigammaFifthsAffinePlane 1) 1).unitInputs := by decide +kernel
theorem R10A2_u7_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 2) 7) = some R10U1Terms := by
  rw [planeGenericClassTerms_eq_of_unitInputs _ _ R10A2_u7_phase]
  exact R10U1_classTerms
theorem R10A2_u9_phase : (planeCls (trigammaFifthsAffinePlane 2) 9).unitInputs = (planeCls (trigammaFifthsAffinePlane 1) 7).unitInputs := by decide +kernel
theorem R10A2_u9_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 2) 9) = some R10U7Terms := by
  rw [planeGenericClassTerms_eq_of_unitInputs _ _ R10A2_u9_phase]
  exact R10U7_classTerms
theorem R10A3_u1_phase : (planeCls (trigammaFifthsAffinePlane 3) 1).unitInputs = (planeCls (trigammaFifthsAffinePlane 1) 7).unitInputs := by decide +kernel
theorem R10A3_u1_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 3) 1) = some R10U7Terms := by
  rw [planeGenericClassTerms_eq_of_unitInputs _ _ R10A3_u1_phase]
  exact R10U7_classTerms
theorem R10A3_u3_phase : (planeCls (trigammaFifthsAffinePlane 3) 3).unitInputs = (planeCls (trigammaFifthsAffinePlane 1) 1).unitInputs := by decide +kernel
theorem R10A3_u3_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 3) 3) = some R10U1Terms := by
  rw [planeGenericClassTerms_eq_of_unitInputs _ _ R10A3_u3_phase]
  exact R10U1_classTerms
theorem R10A3_u7_phase : (planeCls (trigammaFifthsAffinePlane 3) 7).unitInputs = (planeCls (trigammaFifthsAffinePlane 1) 9).unitInputs := by decide +kernel
theorem R10A3_u7_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 3) 7) = some R10U9Terms := by
  rw [planeGenericClassTerms_eq_of_unitInputs _ _ R10A3_u7_phase]
  exact R10U9_classTerms
theorem R10A3_u9_phase : (planeCls (trigammaFifthsAffinePlane 3) 9).unitInputs = (planeCls (trigammaFifthsAffinePlane 1) 3).unitInputs := by decide +kernel
theorem R10A3_u9_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 3) 9) = some R10U3Terms := by
  rw [planeGenericClassTerms_eq_of_unitInputs _ _ R10A3_u9_phase]
  exact R10U3_classTerms
theorem R10A4_u1_phase : (planeCls (trigammaFifthsAffinePlane 4) 1).unitInputs = (planeCls (trigammaFifthsAffinePlane 1) 9).unitInputs := by decide +kernel
theorem R10A4_u1_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 4) 1) = some R10U9Terms := by
  rw [planeGenericClassTerms_eq_of_unitInputs _ _ R10A4_u1_phase]
  exact R10U9_classTerms
theorem R10A4_u3_phase : (planeCls (trigammaFifthsAffinePlane 4) 3).unitInputs = (planeCls (trigammaFifthsAffinePlane 1) 7).unitInputs := by decide +kernel
theorem R10A4_u3_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 4) 3) = some R10U7Terms := by
  rw [planeGenericClassTerms_eq_of_unitInputs _ _ R10A4_u3_phase]
  exact R10U7_classTerms
theorem R10A4_u7_phase : (planeCls (trigammaFifthsAffinePlane 4) 7).unitInputs = (planeCls (trigammaFifthsAffinePlane 1) 3).unitInputs := by decide +kernel
theorem R10A4_u7_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 4) 7) = some R10U3Terms := by
  rw [planeGenericClassTerms_eq_of_unitInputs _ _ R10A4_u7_phase]
  exact R10U3_classTerms
theorem R10A4_u9_phase : (planeCls (trigammaFifthsAffinePlane 4) 9).unitInputs = (planeCls (trigammaFifthsAffinePlane 1) 1).unitInputs := by decide +kernel
theorem R10A4_u9_terms : planeGenericClassTerms (planeCls (trigammaFifthsAffinePlane 4) 9) = some R10U1Terms := by
  rw [planeGenericClassTerms_eq_of_unitInputs _ _ R10A4_u9_phase]
  exact R10U1_classTerms
end CatalanCore.Uniform.ClassD
