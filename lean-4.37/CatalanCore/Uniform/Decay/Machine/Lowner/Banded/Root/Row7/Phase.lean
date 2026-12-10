module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row7.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row7
open SolveAux Numbers.Box
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def phaseTape : List ℤ := raw_ints% [-4064695,27957484,984776,1701027,55296,892157161,168384,52479833,8754016,157439499,2798856076,8029414449,9395473688,24088243347,-1449611,806463,43748037,55521542,-55296,892157161,-416832,127451023,-157571744,2676471483,-3271571308,8029414449,-46656,892157161,-2454624,892157161,-43926228,892157161,-299455512,892157161,-874502952,763486871,-87947555,609062452,257357721,791521661,331155632,343949133]
def phaseRat (i : ℕ) : ℚ := (phaseTape.getD (2*i) 0 : ℚ)/(phaseTape.getD (2*i+1) 1 : ℚ)
def phaseBlocks : List (Phase.Block n) := [.band true (-1) false false (phaseRat 0) [false,true,true,true] [true,true] [true,true],.charge (-36/251) 2 true [0,0,0,0,(128/42483),(14524/127449),(369872/382347),(-6697/3213),1] [false,false,true,true],.charge (-6/119) 2 true [0,0,0,0,(1536/63001),(55760/189003),(phaseRat 1),(-12865/6777),1] [false,false,true,true],.charge 0 4 true [(phaseRat 2),(phaseRat 3),(phaseRat 4),(phaseRat 5),(phaseRat 6),(phaseRat 7),1] [false,false,true,true],.band false (2) false true (phaseRat 8) [false,false,false,true] [true,true] [true,true],.charge 1 1 false [0,0,0,0,(phaseRat 9),(phaseRat 10),(phaseRat 11),(phaseRat 12),(-643148/806463),1] [false,false,false,false],.charge (32/27) 1 false [0,0,0,0,(phaseRat 13),(phaseRat 14),(phaseRat 15),(phaseRat 16),(-18289/29869),1] [false,false,false,false]]
def phaseTable : Phase.Table n where
  blocks := phaseBlocks
  labels := ![-2,-4,-2,0,4,4,3,2]
  samples := ![⟨(phaseRat 17),.left,true⟩,⟨(phaseRat 18),.left,false⟩,⟨(-2895/29869),.left,false⟩,⟨(-3/119),.left,false⟩,⟨(phaseRat 19),.unit,false⟩,⟨(phaseRat 20),.unit,false⟩,⟨(59/54),.node,false⟩,⟨(59/27),.right,false⟩]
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
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row7
