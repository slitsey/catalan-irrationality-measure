module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row17.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row17
open SolveAux Numbers.Box
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def phaseTape : List ℤ := raw_ints% [4056250000,32198817702743,156023500000,32198817702743,4326955000,64013554081,48509400,127263527,141142856,185547985,-4056250000,32198817702743,-318250000,64013554081,-9235000,127263527,-6250000,64013554081,-245250000,64013554081,-7045000,127263527,-1142715184,955110943,-3273823,22133512,162381435,612966091,417380539,419153475]
def phaseRat (i : ℕ) : ℚ := (phaseTape.getD (2*i) 0 : ℚ)/(phaseTape.getD (2*i+1) 1 : ℚ)
def phaseBlocks : List (Phase.Block n) := [.ordinary (.param 1) [true,true],.charge (-50/503) 4 true [0,0,(649/503),(-1152/503),1] [true,true],.charge 0 2 true [(phaseRat 0),(phaseRat 1),(phaseRat 2),(phaseRat 3),(111047/253009),(-952/503),1] [true,true],.band false (2) false true (phaseRat 4) [false,true] [true,true] [true,true],.charge 1 1 false [0,0,(phaseRat 5),(phaseRat 6),(phaseRat 7),(-114800/253009),(-449/503),1] [false,false],.charge (649/503) 1 false [0,0,(phaseRat 8),(phaseRat 9),(phaseRat 10),(-85600/253009),(-303/503),1] [false,false]]
def phaseTable : Phase.Table n where
  blocks := phaseBlocks
  labels := ![-2,-2,2,4,4,3,2]
  samples := ![⟨(phaseRat 11),.left,true⟩,⟨(phaseRat 12),.left,false⟩,⟨(-25/503),.left,false⟩,⟨(phaseRat 13),.unit,false⟩,⟨(phaseRat 14),.unit,false⟩,⟨(576/503),.node,false⟩,⟨(1152/503),.right,false⟩]
theorem phase_block_0 : (phaseBlocks.get ⟨0,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_1 : (phaseBlocks.get ⟨1,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_2 : (phaseBlocks.get ⟨2,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_3 : (phaseBlocks.get ⟨3,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_4 : (phaseBlocks.get ⟨4,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_5 : (phaseBlocks.get ⟨5,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_0 : (phaseTable.samples ⟨0,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_1 : (phaseTable.samples ⟨1,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_2 : (phaseTable.samples ⟨2,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_3 : (phaseTable.samples ⟨3,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_4 : (phaseTable.samples ⟨4,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_5 : (phaseTable.samples ⟨5,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_6 : (phaseTable.samples ⟨6,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_manifest_check : Phase.manifestCheck family (phaseTable.ranges family)=true := by decide +kernel
theorem phase_computed_plan_check : (phaseTable.plan family boxLo boxHi).check=true := by decide +kernel
theorem phase_order_check : phaseTable.orderCheck family boxLo boxHi=true := by decide +kernel
theorem phase_table_check : phaseTable.check family boxLo boxHi=true := by decide +kernel
#print axioms phase_table_check
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row17
