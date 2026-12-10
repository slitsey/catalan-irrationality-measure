module
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Common
public import CatalanCore.Uniform.Root.ClassDRow10Generic.Phase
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
def R10A4U1Value : ClosedExpr := ⟨(Rat.divInt ((raw_ints% [-13192077102017178557]).headD 0) ((raw_ints% [4816853316494069760]).headD 0)),[],[],[],[]⟩
def R10A4U3Value : ClosedExpr := ⟨(Rat.divInt ((raw_ints% [-677268229555289069]).headD 0) ((raw_ints% [247193486627383296]).headD 0)),[],[],[],[]⟩
def R10A4U7Value : ClosedExpr := ⟨(Rat.divInt ((raw_ints% [-4072656013900847]).headD 0) ((raw_ints% [1314249647800320]).headD 0)),[],[],[],[]⟩
def R10A4U9Value : ClosedExpr := ⟨(Rat.divInt ((raw_ints% [-2028596880922945153]).headD 0) ((raw_ints% [350709294528552960]).headD 0)),[],[],[],[]⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem R10A4_u1_unit :
    (planeGenericTemplate (trigammaFifthsAffinePlane 4) 1).integrateSparse (translatedWindow ((trigammaFifthsAffinePlane 4)).skeleton) = some R10A4U1Value := by
  rw [planeGenericTemplate_of_terms (trigammaFifthsAffinePlane 4) (planeModes_single (trigammaFifthsAffinePlane 4) (by decide +kernel)) 1 _ R10A4_u1_terms]
  decide +kernel
#print axioms R10A4_u1_unit
set_option profiler true in
set_option profiler.threshold 1 in
theorem R10A4_u3_unit :
    (planeGenericTemplate (trigammaFifthsAffinePlane 4) 3).integrateSparse (translatedWindow ((trigammaFifthsAffinePlane 4)).skeleton) = some R10A4U3Value := by
  rw [planeGenericTemplate_of_terms (trigammaFifthsAffinePlane 4) (planeModes_single (trigammaFifthsAffinePlane 4) (by decide +kernel)) 3 _ R10A4_u3_terms]
  decide +kernel
#print axioms R10A4_u3_unit
set_option profiler true in
set_option profiler.threshold 1 in
theorem R10A4_u7_unit :
    (planeGenericTemplate (trigammaFifthsAffinePlane 4) 7).integrateSparse (translatedWindow ((trigammaFifthsAffinePlane 4)).skeleton) = some R10A4U7Value := by
  rw [planeGenericTemplate_of_terms (trigammaFifthsAffinePlane 4) (planeModes_single (trigammaFifthsAffinePlane 4) (by decide +kernel)) 7 _ R10A4_u7_terms]
  decide +kernel
#print axioms R10A4_u7_unit
set_option profiler true in
set_option profiler.threshold 1 in
theorem R10A4_u9_unit :
    (planeGenericTemplate (trigammaFifthsAffinePlane 4) 9).integrateSparse (translatedWindow ((trigammaFifthsAffinePlane 4)).skeleton) = some R10A4U9Value := by
  rw [planeGenericTemplate_of_terms (trigammaFifthsAffinePlane 4) (planeModes_single (trigammaFifthsAffinePlane 4) (by decide +kernel)) 9 _ R10A4_u9_terms]
  decide +kernel
#print axioms R10A4_u9_unit
end CatalanCore.Uniform.ClassD
