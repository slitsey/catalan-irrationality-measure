module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row6.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row6
open SolveAux Numbers.Box
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def phaseTape : List ℤ := raw_ints% [-142778288,995538635,6591,1812608,229333,1812608,371293,5568331776,55208413,16704995328,116645321,2088124416,86737729,245661696,55643575,130507776,649064317,814818604,-371293,5568331776,-828269,245661696,-35338745,596606976,-53809769,130507776,-28561,522031104,-1439035,522031104,-64051,1331712,-42959111,130507776,-24805843,21693243,-74781084,536506519,254730671,772129941,336329961,347926796]
def phaseRat (i : ℕ) : ℚ := (phaseTape.getD (2*i) 0 : ℚ)/(phaseTape.getD (2*i+1) 1 : ℚ)
def phaseBlocks : List (Phase.Block n) := [.band true (-1) false false (phaseRat 0) [false,true,true,true] [true,true] [true,true],.charge (-13/96) 2 true [0,0,0,0,(phaseRat 1),(phaseRat 2),(221897/226576),(-8033/3808),1] [false,false,true,true],.charge (-13/238) 2 true [0,0,0,0,(2197/98304),(85345/294912),(5863/9216),(-187/96),1] [false,false,true,true],.charge 0 4 true [(phaseRat 3),(phaseRat 4),(phaseRat 5),(phaseRat 6),(phaseRat 7),(-21005/11424),1] [false,false,true,true],.band false (2) false true (phaseRat 8) [false,false,false,true] [true,true] [true,true],.charge 1 1 false [0,0,0,0,(phaseRat 9),(phaseRat 10),(phaseRat 11),(phaseRat 12),(-9581/11424),1] [false,false,false,false],.charge (39/32) 1 false [0,0,0,0,(phaseRat 13),(phaseRat 14),(phaseRat 15),(phaseRat 16),(-3541/5712),1] [false,false,false,false]]
def phaseTable : Phase.Table n where
  blocks := phaseBlocks
  labels := ![-2,-4,-2,0,4,4,3,2]
  samples := ![⟨(phaseRat 17),.left,true⟩,⟨(phaseRat 18),.left,false⟩,⟨(-2171/22848),.left,false⟩,⟨(-13/476),.left,false⟩,⟨(phaseRat 19),.unit,false⟩,⟨(phaseRat 20),.unit,false⟩,⟨(71/64),.node,false⟩,⟨(71/32),.right,false⟩]
theorem phase_block_0 : (phaseBlocks.get ⟨0,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_1 : (phaseBlocks.get ⟨1,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_2 : (phaseBlocks.get ⟨2,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_3 : (phaseBlocks.get ⟨3,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_4 : (phaseBlocks.get ⟨4,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_5 : (phaseBlocks.get ⟨5,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_6 : (phaseBlocks.get ⟨6,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_0 : (phaseTable.samples ⟨0,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_1 : (phaseTable.samples ⟨1,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_2 : (phaseTable.samples ⟨2,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_3 : (phaseTable.samples ⟨3,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_4 : (phaseTable.samples ⟨4,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_5 : (phaseTable.samples ⟨5,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_6 : (phaseTable.samples ⟨6,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_7 : (phaseTable.samples ⟨7,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_manifest_check : Phase.manifestCheck family (phaseTable.ranges family)=true := by decide +kernel
theorem phase_computed_plan_check : (phaseTable.plan family boxLo boxHi).check=true := by decide +kernel
theorem phase_order_check : phaseTable.orderCheck family boxLo boxHi=true := by decide +kernel
theorem phase_table_check : phaseTable.check family boxLo boxHi=true := by decide +kernel
#print axioms phase_table_check
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row6
