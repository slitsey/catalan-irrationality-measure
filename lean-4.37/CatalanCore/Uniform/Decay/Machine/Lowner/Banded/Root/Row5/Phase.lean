module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row5.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row5
open SolveAux Numbers.Box
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def phaseTape : List ℤ := raw_ints% [-52154115,397152644,760379,1211388,2525,133555527,582305,400666581,172677521,4807998972,358391035,1201999743,813579113,1602666324,721447079,928003769,-2525,133555527,-589880,400666581,-179756081,4807998972,-537773407,1602666324,-25,1535121,-5830,4605363,-15718307,55264356,-346191029,305996188,-51002581,394754576,243100012,783490555,910815307,941761497]
def phaseRat (i : ℕ) : ℚ := (phaseTape.getD (2*i) 0 : ℚ)/(phaseTape.getD (2*i+1) 1 : ℚ)
def phaseBlocks : List (Phase.Block n) := [.band true (-1) false false (phaseRat 0) [false,true,true,true] [true,true] [true,true],.charge (-15/118) 2 true [0,0,0,0,(404/345303),(24700/345303),(117947/115101),(-3832/1827),1] [false,false,true,true],.charge (-2/63) 2 true [0,0,0,0,(7575/403796),(26270/100949),(phaseRat 1),(-9787/5133),1] [false,false,true,true],.charge 0 4 true [(phaseRat 2),(phaseRat 3),(phaseRat 4),(phaseRat 5),(phaseRat 6),(-198683/107793),1] [false,false,true,true],.band false (2) false true (phaseRat 7) [false,false,false,true] [true,true] [true,true],.charge 1 1 false [0,0,0,0,(phaseRat 8),(phaseRat 9),(phaseRat 10),(phaseRat 11),(-90890/107793),1] [false,false,false,false],.charge (101/87) 1 false [0,0,0,0,(phaseRat 12),(phaseRat 13),(-29999/936684),(phaseRat 14),(-2536/3717),1] [false,false,false,false]]
def phaseTable : Phase.Table n where
  blocks := phaseBlocks
  labels := ![-2,-4,-2,0,4,4,3,2]
  samples := ![⟨(phaseRat 15),.left,true⟩,⟨(phaseRat 16),.left,false⟩,⟨(-1181/14868),.left,false⟩,⟨(-1/63),.left,false⟩,⟨(phaseRat 17),.unit,false⟩,⟨(phaseRat 18),.unit,false⟩,⟨(94/87),.node,false⟩,⟨(188/87),.right,false⟩]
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
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row5
