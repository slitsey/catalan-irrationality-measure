module
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Common
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Keys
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
def R6U5ReadsG5 : List (PlaneSymSide × PlaneSymSide) := [(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨1,0,.level [((raw_ints% [-228651554836516524841247860210356978991840194398735568353707968]).headD 0),((raw_ints% [-4171616836414177195195879624232645169279255262584933785306390823]).headD 0),((raw_ints% [-33276045629974793232896575811390815524556299782931133899210408156]).headD 0),((raw_ints% [-151574927507384007096009686346263468840124994234523782585390325112]).headD 0),((raw_ints% [-431216982548997408296617547957872491293611271318308930816274680992]).headD 0),((raw_ints% [-784553228456339553970964172254258374699361715202801386348148640496]).headD 0),((raw_ints% [-891437971959877773886196817561974801330205177057540725098368170432]).headD 0),((raw_ints% [-578317856602173457593671034091462729267895192526363587084656077568]).headD 0),((raw_ints% [-164000837457692008386402595666368335824475783110073204079285118976]).headD 0)] [((raw_ints% [-329586206980726807513275548378107416340811432358386319369245400]).headD 0),((raw_ints% [-5385957421798534385977834645858599199223071131269440900379950920]).headD 0),((raw_ints% [-37718939803905421900118227340570151960759388519717783751183892960]).headD 0),((raw_ints% [-146744986394622985875622635338082085444970995321223415041907149280]).headD 0),((raw_ints% [-342529776102408322620927036871559855127155818959561260592468310400]).headD 0),((raw_ints% [-479694700652803014217693215992013047076659424409557875400695228160]).headD 0),((raw_ints% [-373198208217156974973262459331935569018450036871544952933895592960]).headD 0),((raw_ints% [-124428021659972862820529401391662674993304849531670737271779471360]).headD 0)]⟩,⟨0,0,.zero⟩)]
set_option profiler true in
set_option profiler.threshold 1 in
theorem R6U5_reads_g5 : R6U5KeysG5.map (planeSymWindowRead R6U5Periods R6U5Scale R6U5Src) = R6U5ReadsG5.map some := by
  decide +kernel
#print axioms R6U5_reads_g5
end CatalanCore.Uniform.ClassD
