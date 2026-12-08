module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row10.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row10
open SolveAux Numbers.Box
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def phaseTape : List ℤ := raw_ints% [-59396533,404564969,1800,30658369,92585,30658369,51143201,981067808,320439403,981067808,43895611,122633476,33816745,42899503,-1800,30658369,-94385,30658369,-54163521,981067808,-93650731,245266952,-1600,30658369,-11960,4379767,-5980249,122633476,-40920155,122633476,-897966463,782977288,-87083717,603986564,282763999,737936231,622048957,687273944]
def phaseRat (i : ℕ) : ℚ := (phaseTape.getD (2*i) 0 : ℚ)/(phaseTape.getD (2*i+1) 1 : ℚ)
def phaseBlocks : List (Phase.Block n) := [.band true (-1) false false (phaseRat 0) [false,true,true,true] [true,true] [true,true],.charge (-16/113) 2 true [0,0,0,0,(225/76832),(8395/76832),(8747/9604),(-793/392),1] [false,false,true,true],.charge (-5/98) 2 true [0,0,0,0,(288/12769),(3524/12769),(55497/102152),(-1665/904),1] [false,false,true,true],.charge 0 4 true [(phaseRat 1),(phaseRat 2),(phaseRat 3),(phaseRat 4),(phaseRat 5),(-77065/44296),1] [false,false,true,true],.band false (2) false true (phaseRat 6) [false,false,false,true] [true,true] [true,true],.charge 1 1 false [0,0,0,0,(phaseRat 7),(phaseRat 8),(phaseRat 9),(phaseRat 10),(-32769/44296),1] [false,false,false,false],.charge (9/8) 1 false [0,0,0,0,(phaseRat 11),(phaseRat 12),(phaseRat 13),(phaseRat 14),(-3404/5537),1] [false,false,false,false]]
def phaseTable : Phase.Table n where
  blocks := phaseBlocks
  labels := ![-2,-4,-2,0,4,4,3,2]
  samples := ![⟨(phaseRat 15),.left,true⟩,⟨(phaseRat 16),.left,false⟩,⟨(-2133/22148),.left,false⟩,⟨(-5/196),.left,false⟩,⟨(phaseRat 17),.unit,false⟩,⟨(phaseRat 18),.unit,false⟩,⟨(17/16),.node,false⟩,⟨(17/8),.right,false⟩]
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
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row10
