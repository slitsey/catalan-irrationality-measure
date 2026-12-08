module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row12First.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row12First
open SolveAux Numbers.Box
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def phaseTape : List ℤ := raw_ints% [-82359896,567449059,61833548,78081713,-458805400,400646659,-3213889,22320521,283119211,769517220,791465859,856573846]
def phaseRat (i : ℕ) : ℚ := (phaseTape.getD (2*i) 0 : ℚ)/(phaseTape.getD (2*i+1) 1 : ℚ)
def phaseBlocks : List (Phase.Block n) := [.band true (-1) false false (phaseRat 0) [false,true,true,true] [true,true] [true,true],.charge (-1/7) 2 true [0,0,0,0,(8/4375),(11/125),(4257/4375),(-361/175),1] [false,false,true,true],.charge (-1/25) 2 true [0,0,0,0,(8/343),(97/343),(27/49),(-13/7),1] [false,false,true,true],.charge 0 4 true [(8/214375),(71/30625),(10039/214375),(69438/214375),(12374/30625),(-311/175),1] [false,false,true,true],.band false (2) false true (phaseRat 1) [false,false,false,true] [true,true] [true,true],.charge 1 1 false [0,0,0,0,(-8/214375),(-101/42875),(-10544/214375),(-11426/30625),(-136/175),1] [false,false,false,false],.charge (8/7) 1 false [0,0,0,0,(-1/30625),(-9/4375),(-262/6125),(-9826/30625),(-111/175),1] [false,false,false,false]]
def phaseTable : Phase.Table n where
  blocks := phaseBlocks
  labels := ![-2,-4,-2,0,4,4,3,2]
  samples := ![⟨(phaseRat 2),.left,true⟩,⟨(phaseRat 3),.left,false⟩,⟨(-16/175),.left,false⟩,⟨(-1/50),.left,false⟩,⟨(phaseRat 4),.unit,false⟩,⟨(phaseRat 5),.unit,false⟩,⟨(15/14),.node,false⟩,⟨(15/7),.right,false⟩]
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
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row12First
