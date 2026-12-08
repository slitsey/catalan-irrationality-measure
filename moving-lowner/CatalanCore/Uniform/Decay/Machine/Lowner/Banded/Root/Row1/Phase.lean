module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row1.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row1
open SolveAux Numbers.Box
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def phaseTape : List ℤ := raw_ints% [-27547730,177819029,18083,2592000,469157,2592000,68623,13759200,1549527251,21464352000,8756204957,21464352000,238296209,536608800,-351461,68796000,-1659183083,21464352000,-260384701,536608800,-2177599,38329200,-93230471,268304400,-142722547,123562383,-122782423,856690793]
def phaseRat (i : ℕ) : ℚ := (phaseTape.getD (2*i) 0 : ℚ)/(phaseTape.getD (2*i+1) 1 : ℚ)
def phaseBlocks : List (Phase.Block n) := [.band true (-1) false false (phaseRat 0) [false,true] [true,true] [true,true],.charge (-12/91) 2 true [0,0,0,0,(phaseRat 1),(phaseRat 2),(65129/64800),(-1579/720),1] [false,false],.charge (-13/180) 2 true [0,0,0,0,(963/41405),(5169/16562),(489179/662480),(-15097/7280),1] [false,false],.charge 0 4 true [(107/882000),(phaseRat 3),(phaseRat 4),(phaseRat 5),(phaseRat 6),(-126409/65520),1] [false,false],.charge 1 1 false [0,0,0,0,(-107/882000),(phaseRat 7),(phaseRat 8),(phaseRat 9),(-60889/65520),1] [false,false],.charge (107/80) 1 false [0,0,0,0,(-1/11025),(-653/171990),(phaseRat 10),(phaseRat 11),(-4847/8190),1] [false,false]]
def phaseTable : Phase.Table n where
  blocks := phaseBlocks
  labels := ![-2,-4,-2,0,4,3,2]
  samples := ![⟨(phaseRat 12),.left,true⟩,⟨(phaseRat 13),.left,false⟩,⟨(-3343/32760),.left,false⟩,⟨(-13/360),.left,false⟩,⟨(1/2),.unit,false⟩,⟨(187/160),.node,false⟩,⟨(187/80),.right,false⟩]
theorem phase_block_0 : (phaseBlocks.get ⟨0,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_1 : (phaseBlocks.get ⟨1,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_2 : (phaseBlocks.get ⟨2,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_3 : (phaseBlocks.get ⟨3,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_4 : (phaseBlocks.get ⟨4,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_5 : (phaseBlocks.get ⟨5,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_order_check : phaseTable.orderCheck family boxLo boxHi=true := by decide +kernel
theorem phase_table_check : phaseTable.check family boxLo boxHi=true := by decide +kernel
#print axioms phase_table_check
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row1
