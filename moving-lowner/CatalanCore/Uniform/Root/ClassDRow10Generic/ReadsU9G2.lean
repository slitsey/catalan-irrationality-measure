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
def R10U9ReadsG2 : List (PlaneSymSide × PlaneSymSide) := [(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [27735342612859518838609356626457820483232002550837500]).headD 0),((raw_ints% [950233976875665675608201629632552792420497400685925325]).headD 0),((raw_ints% [13924759107932076944642559530331523990981739840462911518]).headD 0),((raw_ints% [113120838151300777919973759916183874843812698338992824370]).headD 0),((raw_ints% [550101181987414710841708419094281245858822952522269805357]).headD 0),((raw_ints% [1601029214567101700903002368715713667613877784913938801329]).headD 0),((raw_ints% [2581584328073488704621924367468899889347818588069665588851]).headD 0),((raw_ints% [1778605145288655595748254011971172150388715948896925468250]).headD 0)] [((raw_ints% [78100040947099844727602269310600374284470177469555000]).headD 0),((raw_ints% [2386282005705672317288663023215711543414992249316674850]).headD 0),((raw_ints% [30374352082761737251034953067764195888553871338183781282]).headD 0),((raw_ints% [206166878438919912156042397912054284992280634923319634148]).headD 0),((raw_ints% [787014993350990280039074170665767412191326233141864957414]).headD 0),((raw_ints% [1602054591975015164194965719373202691726268782377637996550]).headD 0),((raw_ints% [1358606007271398114536532025708027647478677860011393425756]).headD 0)]⟩)]
set_option profiler true in
set_option profiler.threshold 1 in
theorem R10U9_reads_g2 : R10U9KeysG2.map (planeSymWindowRead R10U9Periods R10U9Scale R10U9Src) = R10U9ReadsG2.map some := by
  decide +kernel
#print axioms R10U9_reads_g2
end CatalanCore.Uniform.ClassD
