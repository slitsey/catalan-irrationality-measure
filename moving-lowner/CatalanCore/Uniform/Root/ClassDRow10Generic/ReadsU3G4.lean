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
def R10U3ReadsG4 : List (PlaneSymSide × PlaneSymSide) := [(⟨1,0,.level [((raw_ints% [-212470284897838467199412861155088521823508828954174009899952918989725008000]).headD 0),((raw_ints% [-1012562115348851536067020728938552226941674808834748027568502555489802834960]).headD 0),((raw_ints% [-2109964809558361076478004956487014798706108370892308521664635085499201148832]).headD 0),((raw_ints% [-2511039178801777493657992135403878214846007207167755428806133172029808933384]).headD 0),((raw_ints% [-1866743418649147423837049145732425981279411631087220452657411254509638345000]).headD 0),((raw_ints% [-887724050105085992660386606672856352772339579374969417261730481261744912245]).headD 0),((raw_ints% [-263719592385200838522660203076490087053070787032423297315011804246352640910]).headD 0),((raw_ints% [-44747423112215249637967270291626991916945597730435839062300547227116757188]).headD 0),((raw_ints% [-3320310695126973798714774395679662929687207228490696987418822852012353856]).headD 0)] [((raw_ints% [-111579655906193634612450030992001026483465215757120562786428909070232584000]).headD 0),((raw_ints% [-454480842141213675986200657304240304105843977887912743032873893664217724960]).headD 0),((raw_ints% [-793344400737394495740164143897791959917563935664854753604607945166670951360]).headD 0),((raw_ints% [-769356759419153171578906886032005534101992989408951064003661351010849519920]).headD 0),((raw_ints% [-447648682100108617629159868178547756784066750465595682220956221649666659820]).headD 0),((raw_ints% [-156275286860593356852494879275866499446257854972639046977388966286571225770]).headD 0),((raw_ints% [-30308394775077580165926562535733653701576991777543009766828618101406524760]).headD 0),((raw_ints% [-2519131594054683085166052354588855097640505158463039111514130247617228160]).headD 0)]⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩)]
set_option profiler true in
set_option profiler.threshold 1 in
theorem R10U3_reads_g4 : R10U3KeysG4.map (planeSymWindowRead R10U3Periods R10U3Scale R10U3Src) = R10U3ReadsG4.map some := by
  decide +kernel
#print axioms R10U3_reads_g4
end CatalanCore.Uniform.ClassD
