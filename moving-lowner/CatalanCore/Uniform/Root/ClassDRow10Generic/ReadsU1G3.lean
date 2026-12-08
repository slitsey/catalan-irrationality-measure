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
def R10U1ReadsG3 : List (PlaneSymSide × PlaneSymSide) := [(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨1,0,.level [((raw_ints% [-138460748526350221426046236496375036494657485489117442841051250]).headD 0),((raw_ints% [-203211169434502488325162106316493150003469415060682641870348675]).headD 0),((raw_ints% [-128163365480694148448507095570688121332864885187160892971950936]).headD 0),((raw_ints% [-45379459047919433593209217485670456663912548504292793620477296]).headD 0),((raw_ints% [-9872307457919185792099162670419830464803148277112934827505280]).headD 0),((raw_ints% [-1352542209475030121060428856071604564604336371629431568934400]).headD 0),((raw_ints% [-114089087727270719006728494810744871518667703414308880440320]).headD 0),((raw_ints% [-5423696834207893217068123147354064196925470174867335225344]).headD 0),((raw_ints% [-111385296663519356813228955619275809916418346072090394624]).headD 0)] [((raw_ints% [-4003544290503953387979227794400131914642707945699995673853750]).headD 0),((raw_ints% [-6861682312251818665773507685597942957143787583989496445942600]).headD 0),((raw_ints% [-4425711883445571439970872567401675329120919126171911862755616]).headD 0),((raw_ints% [-1453440580413444557184239888806007492455130990844834945227520]).headD 0),((raw_ints% [-269383872878280478242242665662777865812499300643770820674560]).headD 0),((raw_ints% [-28639083175540715385308842520913384189942045695773618391040]).headD 0),((raw_ints% [-1634443972308139656988654603491473358923174508277772820480]).headD 0),((raw_ints% [-38912134508559881390360693257479656673382456374777053184]).headD 0)]⟩,⟨0,0,.zero⟩),(⟨1,0,.level [((raw_ints% [370504632235608572664603699357794122892480959325001908790906675]).headD 0),((raw_ints% [690470142343736834324544671566135262825246266693052709366951246]).headD 0),((raw_ints% [501376723524133058551181415133262859114355910237823130484738970]).headD 0),((raw_ints% [193237505329418662450164361144222076727713219731291174516129704]).headD 0),((raw_ints% [44212109108116630894331470216239524268396324527871474507477120]).headD 0),((raw_ints% [6231965124436700884333520399067620403135043540950264261131520]).headD 0),((raw_ints% [533110047602258866860808356119591907690784698603238647128064]).headD 0),((raw_ints% [25456294141071337088546896853279293047566787183511949445120]).headD 0),((raw_ints% [521725529077991520922622728928209688995631549824879763456]).headD 0)] [((raw_ints% [44069473553836587900852670532501385409138383159008560391863650]).headD 0),((raw_ints% [79568850985352640425904329761259938966663272831807600145789716]).headD 0),((raw_ints% [48144281218285940830435319837413132885953048554016824432266752]).headD 0),((raw_ints% [14535215022332700655025043134927084621405528815264108733140800]).headD 0),((raw_ints% [2477800422212556607971167956388717390081423732546736738044160]).headD 0),((raw_ints% [243678480579576470661571480878506741222143674329849754946560]).headD 0),((raw_ints% [12951963165770890797086735667818971169141102223057602617344]).headD 0),((raw_ints% [289066411137730840415780455569057561535682356144187424768]).headD 0)]⟩,⟨0,0,.zero⟩)]
set_option profiler true in
set_option profiler.threshold 1 in
theorem R10U1_reads_g3 : R10U1KeysG3.map (planeSymWindowRead R10U1Periods R10U1Scale R10U1Src) = R10U1ReadsG3.map some := by
  decide +kernel
#print axioms R10U1_reads_g3
end CatalanCore.Uniform.ClassD
