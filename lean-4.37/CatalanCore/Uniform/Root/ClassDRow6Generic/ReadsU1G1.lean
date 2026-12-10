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
def R6U1ReadsG1 : List (PlaneSymSide × PlaneSymSide) := [(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨1,0,.level [((raw_ints% [73465486181555590373745780000]).headD 0),((raw_ints% [35105292560149065537726954600]).headD 0),((raw_ints% [-118404341688782553629300337844]).headD 0),((raw_ints% [-150855129835360277745472106326]).headD 0),((raw_ints% [-73114438814763225407313498555]).headD 0),((raw_ints% [-16372257396965430668063041490]).headD 0),((raw_ints% [-1415606632364191422778960064]).headD 0)] [((raw_ints% [16135432282783167328854000000]).headD 0),((raw_ints% [-22623662386329738585755209200]).headD 0),((raw_ints% [-59586019505062269680620473288]).headD 0),((raw_ints% [-39498274160089656021740792364]).headD 0),((raw_ints% [-10854023574752813588070212898]).headD 0),((raw_ints% [-1090999058800475687131740744]).headD 0)]⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [21681163948795583494811202037009969200]).headD 0),((raw_ints% [67284636115597041536371753962126763728]).headD 0),((raw_ints% [89190943128640867701346546684347736280]).headD 0),((raw_ints% [65465717437309604893516001951869870112]).headD 0),((raw_ints% [28736793693113140799959399693408463747]).headD 0),((raw_ints% [7544303050847922583284571510014478099]).headD 0),((raw_ints% [1096889971458516950483869743692932792]).headD 0),((raw_ints% [68139737965133010030889869988993840]).headD 0)] [((raw_ints% [1901208016687510011581214280474096800]).headD 0),((raw_ints% [5395654590566150487373615962477410112]).headD 0),((raw_ints% [6290592224359994732747895166955431056]).headD 0),((raw_ints% [3861787576136121038928995834094485328]).headD 0),((raw_ints% [1318395775292672207876847032317765434]).headD 0),((raw_ints% [237616148898607117426593145359360432]).headD 0),((raw_ints% [17682535720497219228393641783118240]).headD 0)]⟩),(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [-196756562835319920215411658485865470490000]).headD 0),((raw_ints% [1116115049156068773556816291972140319246800]).headD 0),((raw_ints% [3482323503999879792020449140566063911969656]).headD 0),((raw_ints% [3835448737918833005885667949045576824220352]).headD 0),((raw_ints% [2170136472212048097947303870421832656812359]).headD 0),((raw_ints% [679919060576306316708639285231557233765611]).headD 0),((raw_ints% [112622734522654699217579877659273349592120]).headD 0),((raw_ints% [7728310111393127472910714889036740081328]).headD 0)] [((raw_ints% [-17253462751439153355099519595302428460000]).headD 0),((raw_ints% [559924490019883456003265689133533563547200]).headD 0),((raw_ints% [1130886302106943414531827494471194443622224]).headD 0),((raw_ints% [892066316037651272560080159186116647756560]).headD 0),((raw_ints% [349799592032126030258286964915699320117234]).headD 0),((raw_ints% [68424378474277323903610841475813843078384]).headD 0),((raw_ints% [5347668457258669966147728017204305060128]).headD 0)]⟩),(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [-2067482350082989470489203688650051995800000]).headD 0),((raw_ints% [-1890314001694647520523309476899298544331600]).headD 0),((raw_ints% [2716585991274832608359411299781208987207216]).headD 0),((raw_ints% [5314503106526902709994363160027280786937544]).headD 0),((raw_ints% [3590122448619227812904670683383826450147380]).headD 0),((raw_ints% [1226121283801879394820571240644696732254679]).headD 0),((raw_ints% [213566040900594073388657010051021348294659]).headD 0),((raw_ints% [15136771667546103834249413724345823278500]).headD 0)] [((raw_ints% [-517074422173569456055929663761093232240000]).headD 0),((raw_ints% [294798057876358816081369632234030724730400]).headD 0),((raw_ints% [1746105001242810091949054716005985718342400]).headD 0),((raw_ints% [1662105467891290545124415605321547214424176]).headD 0),((raw_ints% [705472394042499026321631973642809759380856]).headD 0),((raw_ints% [144067081606388840087375888921252579616762]).headD 0),((raw_ints% [11562380201529265881022034629123031160408]).headD 0)]⟩),(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [5375237954960368784398281797512542623823759643200]).headD 0),((raw_ints% [15330929412841878766318861550120405038710127353204]).headD 0),((raw_ints% [18687422681548809567854243469387151655798150791452]).headD 0),((raw_ints% [12622896395310180877401003607068204768526528246201]).headD 0),((raw_ints% [5104102884815048586849777699111257600530750166353]).headD 0),((raw_ints% [1235708016359892711946902222357107986231344140094]).headD 0),((raw_ints% [165881881316131703947021224866531841331076874380]).headD 0),((raw_ints% [9526418069600145724707874023899389955263646000]).headD 0)] [((raw_ints% [2189035255039685292637473704485323015462096254400]).headD 0),((raw_ints% [5074771433758051664128438460018095692553244064600]).headD 0),((raw_ints% [4901668058780406735318334706001476814235362904704]).headD 0),((raw_ints% [2524902271325585598614848862410701665525131699230]).headD 0),((raw_ints% [731546467512339271473306060771722817830465574984]).headD 0),((raw_ints% [113034685025891862439143369656078824587930816504]).headD 0),((raw_ints% [7276853354113652657816503626046354398989737248]).headD 0)]⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩)]
set_option profiler true in
set_option profiler.threshold 1 in
theorem R6U1_reads_g1 : R6U1KeysG1.map (planeSymWindowRead R6U1Periods R6U1Scale R6U1Src) = R6U1ReadsG1.map some := by
  decide +kernel
#print axioms R6U1_reads_g1
end CatalanCore.Uniform.ClassD
