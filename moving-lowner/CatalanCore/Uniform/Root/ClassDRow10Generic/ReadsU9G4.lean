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
def R10U9ReadsG4 : List (PlaneSymSide × PlaneSymSide) := [(⟨1,0,.level [((raw_ints% [-1805367077473397119291312577124800721035050067363241943141084805277062750]).headD 0),((raw_ints% [-70964915647952258383794210991951750701014214633346763117976469813327511655]).headD 0),((raw_ints% [-1218525003369823689852908367637299593375916486083271255171738267874986483061]).headD 0),((raw_ints% [-11936526679320983598627291679169493013572770588499647770457315535650506818932]).headD 0),((raw_ints% [-72952973732015049306043449032674862053641834689522332485875308289991479610525]).headD 0),((raw_ints% [-284822021541704290729498701569126964557449272112731576649477424995749178954285]).headD 0),((raw_ints% [-693595198876012346197189953324663067158433335091780198132422559587472907120880]).headD 0),((raw_ints% [-963051953871952408142856761613311831058794078442188148050930875967992452402924]).headD 0),((raw_ints% [-583629123245886555768036337734302393271329170615451903858675679274567175431863]).headD 0)] [((raw_ints% [-5033884543284055640499055966065810975441249512699304232257380251258984500]).headD 0),((raw_ints% [-179273050475680031386589854885271434681475515324308112705206142340981178330]).headD 0),((raw_ints% [-2735811016189838028596769259205753918524602041468547659989953587971704569280]).headD 0),((raw_ints% [-23191151298984133337412443340129665097145119970341049844403594929395888712910]).headD 0),((raw_ints% [-117936674572025429449687933546723864207688826345107392839293509176535825243110]).headD 0),((raw_ints% [-359805018929481363376664340572930333272699482339997470101646431109336228336210]).headD 0),((raw_ints% [-609754394789198852588441613631901269165347379542240228952200442234406203347480]).headD 0),((raw_ints% [-442801502201866414617493209255994955882334494364966198007298433048325891446930]).headD 0)]⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩)]
set_option profiler true in
set_option profiler.threshold 1 in
theorem R10U9_reads_g4 : R10U9KeysG4.map (planeSymWindowRead R10U9Periods R10U9Scale R10U9Src) = R10U9ReadsG4.map some := by
  decide +kernel
#print axioms R10U9_reads_g4
end CatalanCore.Uniform.ClassD
