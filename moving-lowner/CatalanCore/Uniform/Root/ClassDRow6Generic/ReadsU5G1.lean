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
def R6U5ReadsG1 : List (PlaneSymSide × PlaneSymSide) := [(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [586503615471113751279251761880954424]).headD 0),((raw_ints% [8874018898640618064186663703696650645]).headD 0),((raw_ints% [57474934457878248029934864223529035130]).headD 0),((raw_ints% [206557935488175066689628447012419160296]).headD 0),((raw_ints% [444864182635286509665165736362428573264]).headD 0),((raw_ints% [574154806561592815254186760196310177424]).headD 0),((raw_ints% [411166245069723676357212684927800579872]).headD 0),((raw_ints% [126032912118066088619236962987752128000]).headD 0)] [((raw_ints% [333240604523578396819117848427694766]).headD 0),((raw_ints% [4314066393998449069010560282949117316]).headD 0),((raw_ints% [23227369978050979369050336086156232576]).headD 0),((raw_ints% [66573795428890907628492893634751004160]).headD 0),((raw_ints% [107133505378294116289278180772515207456]).headD 0),((raw_ints% [91782358438405243152697035514345678272]).headD 0),((raw_ints% [32706046971098595482072899102804608000]).headD 0)]⟩),(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [-1120808409165298378694650116954503904264]).headD 0),((raw_ints% [8697574194733863922274810078697880340265]).headD 0),((raw_ints% [236089274812579307497995942150757455316914]).headD 0),((raw_ints% [1546759626646535860531240873486160246691368]).headD 0),((raw_ints% [4955273496918534229585247330203660139008720]).headD 0),((raw_ints% [8656390829771617775075602336102457174542416]).headD 0),((raw_ints% [7943448882017143206395409119666590455397792]).headD 0),((raw_ints% [3010108193919178832999259744709789225522688]).headD 0)] [((raw_ints% [-636822795244558316321334208345324697826]).headD 0),((raw_ints% [23831941947728024472731292539100481345188]).headD 0),((raw_ints% [327332622179445293665400365493261369785728]).headD 0),((raw_ints% [1595876437061523858362135454350837192569344]).headD 0),((raw_ints% [3788957532562043641932490513802681587374624]).headD 0),((raw_ints% [4452763831940767567994302610753412816311232]).headD 0),((raw_ints% [2082869399589317703264544668665421161407488]).headD 0)]⟩),(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [-26108672839833499106934952155281622298830]).headD 0),((raw_ints% [-307291704438163632120319003750167540635655]).headD 0),((raw_ints% [-1369001452519383992665561367639629283789670]).headD 0),((raw_ints% [-2481625799847943405932677884810930421678600]).headD 0),((raw_ints% [384683054889610250833987669483972448958880]).headD 0),((raw_ints% [8554614702777369154967890611678228446250480]).headD 0),((raw_ints% [12406966345846765635128103305957670266369120]).headD 0),((raw_ints% [5895638214464820939559960999948754269136000]).headD 0)] [((raw_ints% [-27471863587763287552517676269804435725206]).headD 0),((raw_ints% [-251517817448946459761557272253751894625252]).headD 0),((raw_ints% [-699988668468689768975349629829445924725312]).headD 0),((raw_ints% [180883892388763103627206961592267830757984]).headD 0),((raw_ints% [4395206536037391341948800383750238712576544]).headD 0),((raw_ints% [7863672831103797878749977858015387050046912]).headD 0),((raw_ints% [4503444463819304126345529038031919544986368]).headD 0)]⟩),(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [26697809229158821822248465476877243986558568711]).headD 0),((raw_ints% [425066748174444764496533820950278537081127528562]).headD 0),((raw_ints% [2897992629251315207448637924442186038065178014072]).headD 0),((raw_ints% [10966836686397599685358283022495683218393122728896]).headD 0),((raw_ints% [24877828693664097645890296151995868687984405685136]).headD 0),((raw_ints% [33827342934258919558959231058323034598137620335328]).headD 0),((raw_ints% [25526952184285487352207517764159496745045123748992]).headD 0),((raw_ints% [8246582908864812937418891048288319521496671360000]).headD 0)] [((raw_ints% [38813673569481348171469795020771644800862505600]).headD 0),((raw_ints% [543974918396852027817116083420817193082585260720]).headD 0),((raw_ints% [3176418352247724589600330234604011853148295992480]).headD 0),((raw_ints% [9891713646149921078593860621097895336553752356800]).headD 0),((raw_ints% [17326248463244004375232619123949748519800862062720]).headD 0),((raw_ints% [16185020138006269331044227909743482304169719976960]).headD 0),((raw_ints% [6299237978211889839767072197237527782745132103680]).headD 0)]⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩)]
set_option profiler true in
set_option profiler.threshold 1 in
theorem R6U5_reads_g1 : R6U5KeysG1.map (planeSymWindowRead R6U5Periods R6U5Scale R6U5Src) = R6U5ReadsG1.map some := by
  decide +kernel
#print axioms R6U5_reads_g1
end CatalanCore.Uniform.ClassD
