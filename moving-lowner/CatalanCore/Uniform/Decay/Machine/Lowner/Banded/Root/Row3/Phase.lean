module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row3.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row3
open SolveAux Numbers.Box
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def phaseTape : List ℤ := raw_ints% [-125502120,898627417,7575,1615184,4313831,4845552,760379,1211388,1704375,22489822016,4829625,1405613876,1222892025,22489822016,31668645,95295856,1886651,4845552,461113114,591247627,-1704375,22489822016,-78978375,22489822016,-344775,5955991,-630255,1615184,-50625,775511104,-2338875,775511104,-81225,1643032,-867903061,761485797,-132448877,993284410,151013789,473986942,405183125,421497089]
def phaseRat (i : ℕ) : ℚ := (phaseTape.getD (2*i) 0 : ℚ)/(phaseTape.getD (2*i+1) 1 : ℚ)
def phaseBlocks : List (Phase.Block n) := [.band true (-1) false false (phaseRat 0) [false,true,true,true] [true,true] [true,true],.charge (-15/118) 2 true [0,0,0,0,(phaseRat 1),(56065/403796),(phaseRat 2),(-20879/10266),1] [false,false,true,true],.charge (-15/236) 2 true [0,0,0,0,(7575/403796),(26270/100949),(phaseRat 3),(-9787/5133),1] [false,false,true,true],.charge 0 4 true [(phaseRat 4),(phaseRat 5),(phaseRat 6),(phaseRat 7),(phaseRat 8),(-18269/10266),1] [false,false,true,true],.band false (2) false true (phaseRat 9) [false,false,false,true] [true,true] [true,true],.charge 1 1 false [0,0,0,0,(phaseRat 10),(phaseRat 11),(phaseRat 12),(phaseRat 13),(-8003/10266),1] [false,false,false,false],.charge (101/87) 1 false [0,0,0,0,(phaseRat 14),(phaseRat 15),(phaseRat 16),(-18315/55696),(-73/118),1] [false,false,false,false]]
def phaseTable : Phase.Table n where
  blocks := phaseBlocks
  labels := ![-2,-4,-2,0,4,4,3,2]
  samples := ![⟨(phaseRat 17),.left,true⟩,⟨(phaseRat 18),.left,false⟩,⟨(-45/472),.left,false⟩,⟨(-15/472),.left,false⟩,⟨(phaseRat 19),.unit,false⟩,⟨(phaseRat 20),.unit,false⟩,⟨(94/87),.node,false⟩,⟨(188/87),.right,false⟩]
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
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row3
