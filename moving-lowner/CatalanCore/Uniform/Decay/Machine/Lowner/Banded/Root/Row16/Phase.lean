module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row16.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row16
open SolveAux Numbers.Box
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def phaseTape : List ℤ := raw_ints% [930389312167,33879022214500,2700706848777,8469755553625,2982556337,5037772820,491278829,648150443,-930389312167,33879022214500,-1744716239,5037772820,-559464409,25188864100,-6948470851,25188864100,-493856141,417242406,-27852008,167454289,264043694,994750041,952670132,959837103]
def phaseRat (i : ℕ) : ℚ := (phaseTape.getD (2*i) 0 : ℚ)/(phaseTape.getD (2*i+1) 1 : ℚ)
def phaseBlocks : List (Phase.Block n) := [.ordinary (.param 1) [true,true],.charge (-23653/158710) 2 true [0,0,0,0,(1663/1345),(-3008/1345),1] [true,true],.charge 0 4 true [(phaseRat 0),(phaseRat 1),(phaseRat 2),(-153819/79355),1] [true,true],.band false (2) false true (phaseRat 3) [false,true] [true,true] [true,true],.charge 1 1 false [0,0,0,0,(phaseRat 4),(phaseRat 5),(-74464/79355),1] [false,false],.charge (1663/1345) 1 false [0,0,0,0,(phaseRat 6),(phaseRat 7),(-55702/79355),1] [false,false]]
def phaseTable : Phase.Table n where
  blocks := phaseBlocks
  labels := ![-2,-2,0,4,4,3,2]
  samples := ![⟨(phaseRat 8),.left,true⟩,⟨(phaseRat 9),.left,false⟩,⟨(-23653/317420),.left,false⟩,⟨(phaseRat 10),.unit,false⟩,⟨(phaseRat 11),.unit,false⟩,⟨(1504/1345),.node,false⟩,⟨(3008/1345),.right,false⟩]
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
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row16
