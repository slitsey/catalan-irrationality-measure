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
def R10U1ReadsG2 : List (PlaneSymSide × PlaneSymSide) := [(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [619988644728159691722811899561247382373188529244773000]).headD 0),((raw_ints% [535875963145303129281347161553072736534328901647736529]).headD 0),((raw_ints% [178751426327898913987883951857030142979792023752807968]).headD 0),((raw_ints% [27689495085667690041910635238147921536102947411802864]).headD 0),((raw_ints% [1536042283373905777027912688596388643027470481272256]).headD 0),((raw_ints% [-93855712104094612678354587626892660078653983368192]).headD 0),((raw_ints% [-15778305078984251638375302805838831787082513685504]).headD 0),((raw_ints% [-559351838068314742655414832736629786730586423296]).headD 0)] [((raw_ints% [134904751814031263267349124287896287948111045580017050]).headD 0),((raw_ints% [83117384075221121638787567683977749920742391174834744]).headD 0),((raw_ints% [19417785114565576410842005299039822456565857730993632]).headD 0),((raw_ints% [1975210716304998730210396983062967245820748156004736]).headD 0),((raw_ints% [49495267865607859695382765306532380259389003138560]).headD 0),((raw_ints% [-5273202283733790735279799971598958154880579147776]).headD 0),((raw_ints% [-293431180764765735389057281727024567713578909696]).headD 0)]⟩),(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [670206003180348395414631207599763735563199311406828750]).headD 0),((raw_ints% [630295693405144174062437478224395385564504189926229475]).headD 0),((raw_ints% [239011594014217159043436136322125010553147329520839004]).headD 0),((raw_ints% [46833899594129301638448897609368057438744721363976992]).headD 0),((raw_ints% [4954155241221475627070485510692624632825359897073280]).headD 0),((raw_ints% [256528607917828809135965983387383324585750059725568]).headD 0),((raw_ints% [3547488306016570934147446644765624614657901607936]).headD 0),((raw_ints% [-113550423128694198966953231736337702479099002880]).headD 0)] [((raw_ints% [141348079202730238883717067882505561850908035852581250]).headD 0),((raw_ints% [93832589293155542406145613993539827915087750392733600]).headD 0),((raw_ints% [24822485901875343076780648981405365389204104041585504]).headD 0),((raw_ints% [3258226598569392504092007504541745567397686962128768]).headD 0),((raw_ints% [209644096382956331815733447621312881012911618281472]).headD 0),((raw_ints% [4946666433371212955317314303429651566395671054336]).headD 0),((raw_ints% [-29466790935975232073071255439435112898502983680]).headD 0)]⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩)]
set_option profiler true in
set_option profiler.threshold 1 in
theorem R10U1_reads_g2 : R10U1KeysG2.map (planeSymWindowRead R10U1Periods R10U1Scale R10U1Src) = R10U1ReadsG2.map some := by
  decide +kernel
#print axioms R10U1_reads_g2
end CatalanCore.Uniform.ClassD
