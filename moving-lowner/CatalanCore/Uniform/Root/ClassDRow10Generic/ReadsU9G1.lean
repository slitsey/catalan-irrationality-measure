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
def R10U9ReadsG1 : List (PlaneSymSide × PlaneSymSide) := [(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨1,0,.level [((raw_ints% [-131781781838418723363186297398237500]).headD 0),((raw_ints% [-3849457157115273409846153676001620975]).headD 0),((raw_ints% [-46726845451134417788259616489609469092]).headD 0),((raw_ints% [-301618354358104625026885957071303300591]).headD 0),((raw_ints% [-1091615410850404131441960772836689770734]).headD 0),((raw_ints% [-2099555045120298769238308842439390940220]).headD 0),((raw_ints% [-1675869116869669111969385082464896917888]).headD 0)] [((raw_ints% [-375867689151553250181563379880215000]).headD 0),((raw_ints% [-9580557536209191560762630457551757150]).headD 0),((raw_ints% [-97660741265900022069730659788946752616]).headD 0),((raw_ints% [-497662708212963676673541646603166448198]).headD 0),((raw_ints% [-1267763736899991785636142761075558304588]).headD 0),((raw_ints% [-1291581705946126433289845845057626530448]).headD 0)]⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [67381381933343121678701951360991860000]).headD 0),((raw_ints% [2131175999877376168718064396231457293100]).headD 0),((raw_ints% [28806438857200299309682144853046956997929]).headD 0),((raw_ints% [215686715996090037555891573456134646400167]).headD 0),((raw_ints% [966087059904071457333091466864246569645605]).headD 0),((raw_ints% [2588474851918858082648875529416708529795043]).headD 0),((raw_ints% [3841166937064805505078887005545730281217686]).headD 0),((raw_ints% [2435315271965627992022509150453029294021720]).headD 0)] [((raw_ints% [77915865053948355091906532901348600000]).headD 0),((raw_ints% [2115772500292557239258012108450651112600]).headD 0),((raw_ints% [23843784293986340094049782123213353614554]).headD 0),((raw_ints% [142741358505953623142725048331748881969268]).headD 0),((raw_ints% [478807895959871091548553357433193248286922]).headD 0),((raw_ints% [853502638647540137306944347840347408977236]).headD 0),((raw_ints% [631974095780052039822818419887039509251920]).headD 0)]⟩),(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [-905124196219800008263307793646374608000]).headD 0),((raw_ints% [-26974308511100975257421752972934494941904]).headD 0),((raw_ints% [-338780312431449978297076285489303220689448]).headD 0),((raw_ints% [-2314041249095765970315115693480452852513459]).headD 0),((raw_ints% [-9221889878185917005609023312696504475934021]).headD 0),((raw_ints% [-21212182531030887980603583693923800799645643]).headD 0),((raw_ints% [-25582558230124166207342798811310809357633501]).headD 0),((raw_ints% [-11996415654972440948633695575420794409552774]).headD 0)] [((raw_ints% [-1893736182687210734619844465165733548800]).headD 0),((raw_ints% [-49308910741520233522656725880350181344544]).headD 0),((raw_ints% [-522797913151412998143573131898950707904112]).headD 0),((raw_ints% [-2863147306236045766183607731670434101067926]).headD 0),((raw_ints% [-8409888035531046141185421413447194225489860]).headD 0),((raw_ints% [-12178996392377006033398532277542762631859134]).headD 0),((raw_ints% [-6293216846734602785172768402978036765023124]).headD 0)]⟩),(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [-35594009016343635324954578985143681459600000]).headD 0),((raw_ints% [-964304849895976637578967172054914893984448400]).headD 0),((raw_ints% [-10501565496758000851547161902203186790036069576]).headD 0),((raw_ints% [-56689355023302323949765635368786993458991552295]).headD 0),((raw_ints% [-140541292834966992805729654147278464504272089309]).headD 0),((raw_ints% [-27171952485787822729437717559050740086907587143]).headD 0),((raw_ints% [553970903121651944976312742943653454762382225723]).headD 0),((raw_ints% [781427760794582619504699369971965716704660702250]).headD 0)] [((raw_ints% [-74471175384174562138925383592642471806560000]).headD 0),((raw_ints% [-1686818018485895553586131551681797239053911200]).headD 0),((raw_ints% [-14164434960397186660804544251310918073096544944]).headD 0),((raw_ints% [-47757602930609027292243602369615615951524698366]).headD 0),((raw_ints% [-2053925463262426972232417035673985667705353588]).headD 0),((raw_ints% [354035256086002791308869489040662473600402598650]).headD 0),((raw_ints% [596901708553113424484940512045401754510202981948]).headD 0)]⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩)]
set_option profiler true in
set_option profiler.threshold 1 in
theorem R10U9_reads_g1 : R10U9KeysG1.map (planeSymWindowRead R10U9Periods R10U9Scale R10U9Src) = R10U9ReadsG1.map some := by
  decide +kernel
#print axioms R10U9_reads_g1
end CatalanCore.Uniform.ClassD
