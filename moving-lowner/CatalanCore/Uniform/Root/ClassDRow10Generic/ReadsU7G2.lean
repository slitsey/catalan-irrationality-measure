module
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Common
public import CatalanCore.Uniform.Root.ClassDRow10Generic.Keys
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
def R10U7ReadsG2 : List (PlaneSymSide × PlaneSymSide) := [(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨1,0,.level [((raw_ints% [-1193629450673655912667391379953759809054572603950593027014375]).headD 0),((raw_ints% [-15146248919133611009813456761812393594365320851794289093085450]).headD 0),((raw_ints% [-84050094742591540536578473971860879954789015232727491718403104]).headD 0),((raw_ints% [-266410145829411033947941745044490461353863732499956812965405104]).headD 0),((raw_ints% [-527544190883098255543439867760429246880805996522167715024011120]).headD 0),((raw_ints% [-668283127265288159621217790353381574761934550621452408631719200]).headD 0),((raw_ints% [-528876034264007924780497378982891861753030934271259958879114880]).headD 0),((raw_ints% [-239066730531376630007157730612693076182753986222670263242159616]).headD 0),((raw_ints% [-47257486443764122744633201580243989104542223487825166033227776]).headD 0)] [((raw_ints% [-642390496993887001986171810562978960436645031725139224190000]).headD 0),((raw_ints% [-7160674882935670798116681885099924462798981854018037483016400]).headD 0),((raw_ints% [-34191673065521956022583107176483550455203268161729337630773984]).headD 0),((raw_ints% [-90657004210061333643834100273428061879711984316888607511020480]).headD 0),((raw_ints% [-144151779876543664689263580923511822961173658770824612991085440]).headD 0),((raw_ints% [-137459927937582316681854336706519731217405209229884838662184960]).headD 0),((raw_ints% [-72785755238233382923385430275347672209192357711837847207403520]).headD 0),((raw_ints% [-16509267597421261883439607268413519056827372687947469202825216]).headD 0)]⟩,⟨0,0,.zero⟩)]
set_option profiler true in
set_option profiler.threshold 1 in
theorem R10U7_reads_g2 : R10U7KeysG2.map (planeSymWindowRead R10U7Periods R10U7Scale R10U7Src) = R10U7ReadsG2.map some := by
  decide +kernel
#print axioms R10U7_reads_g2
end CatalanCore.Uniform.ClassD
