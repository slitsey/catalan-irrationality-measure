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
def R6U5ReadsG2 : List (PlaneSymSide × PlaneSymSide) := [(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨1,0,.level [((raw_ints% [-181240914143090470124532503854104382190079461118069]).headD 0),((raw_ints% [-3160975556487535202390314966134082784446481437692078]).headD 0),((raw_ints% [-24095916808446895538627033729041737488852892956030364]).headD 0),((raw_ints% [-104857502264279623130791954355840293841405782664766920]).headD 0),((raw_ints% [-284904940034684028881905827953754960034617125887998640]).headD 0),((raw_ints% [-494923055596524776005819828991083449926559388273892512]).headD 0),((raw_ints% [-536791736008341243513032606144619215441779764022644544]).headD 0),((raw_ints% [-332337852999966556007895691801442112621236767915978112]).headD 0),((raw_ints% [-89922759997049866259101757440208918338305599481850880]).headD 0)] [((raw_ints% [-130773361287950129638065853642528361850238769072400]).headD 0),((raw_ints% [-2009667921649230841889805860718514726764641926784880]).headD 0),((raw_ints% [-13221516130117239777036584977381985361073411524119520]).headD 0),((raw_ints% [-48271445326598356034458154197302352618081079618267520]).headD 0),((raw_ints% [-105626646976830380670736205903931519189818222570538240]).headD 0),((raw_ints% [-138526301061727717208493818049619315723611099214260480]).headD 0),((raw_ints% [-100820318866539610468671573796085455402626962954764800]).headD 0),((raw_ints% [-31414258768430111153600671309149505108356379155118080]).headD 0)]⟩,⟨0,0,.zero⟩)]
set_option profiler true in
set_option profiler.threshold 1 in
theorem R6U5_reads_g2 : R6U5KeysG2.map (planeSymWindowRead R6U5Periods R6U5Scale R6U5Src) = R6U5ReadsG2.map some := by
  decide +kernel
#print axioms R6U5_reads_g2
end CatalanCore.Uniform.ClassD
