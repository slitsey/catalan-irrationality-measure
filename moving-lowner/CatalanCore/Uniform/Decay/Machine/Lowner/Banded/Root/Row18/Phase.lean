module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row18.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row18
open SolveAux Numbers.Box
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def phaseTape : List ℤ := raw_ints% [-385165,3119724,2026886024396800000000,88524497314745283188122409,117693568184762368000000,88524497314745283188122409,780672484505912320000,27586318888982637328801,17036377321670400,67689345391732007,100591518383,166091296849,532629509,667654908,-2026886024396800000000,88524497314745283188122409,-37307713994752000000,27586318888982637328801,-2007101578240000,67689345391732007,-46727532800,166091296849,-547363225600000000,27586318888982637328801,-32257644281856000000,27586318888982637328801,-1728605086720000,67689345391732007,-39901638400,166091296849,-1117954814,994916027,-24814237,261207446,43615511,116046018,406265939,440676131]
def phaseRat (i : ℕ) : ℚ := (phaseTape.getD (2*i) 0 : ℚ)/(phaseTape.getD (2*i+1) 1 : ℚ)
def phaseBlocks : List (Phase.Block n) := [.band true (-1) false false (phaseRat 0) [false,true,true,true] [true,true] [true,true],.charge (-27200/407543) 4 true [0,0,0,0,(3703/3209),(-6912/3209),1] [false,false,true,true],.charge 0 4 true [(phaseRat 1),(phaseRat 2),(phaseRat 3),(phaseRat 4),(phaseRat 5),(-769024/407543),1] [false,false,true,true],.band false (2) false true (phaseRat 6) [false,false,false,true] [true,true] [true,true],.charge 1 1 false [0,0,0,0,(phaseRat 7),(phaseRat 8),(phaseRat 9),(phaseRat 10),(-361481/407543),1] [false,false,false,false],.charge (3703/3209) 1 false [0,0,0,0,(phaseRat 11),(phaseRat 12),(phaseRat 13),(phaseRat 14),(-298743/407543),1] [false,false,false,false]]
def phaseTable : Phase.Table n where
  blocks := phaseBlocks
  labels := ![-2,-4,0,4,4,3,2]
  samples := ![⟨(phaseRat 15),.left,true⟩,⟨(phaseRat 16),.left,false⟩,⟨(-13600/407543),.left,false⟩,⟨(phaseRat 17),.unit,false⟩,⟨(phaseRat 18),.unit,false⟩,⟨(3456/3209),.node,false⟩,⟨(6912/3209),.right,false⟩]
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
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row18
