module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row19.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row19
open SolveAux Numbers.Box
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def phaseTape : List ℤ := raw_ints% [-18784931,151257628,7405568,542299039909225,913588224,542299039909225,46664547328,542299039909225,1505254912,649459928035,133364784,3888981605,29536444,116436575,1540049,2788900,-7405568,542299039909225,-920993792,542299039909225,-56988672,649459928035,-9354752,3888981605,-854608,23287315,-262144,21691961596369,-32571392,21691961596369,-10063872,129891985607,-1648640,777796321,-150080,4657463,-72369635,64361534,-76364311,888661140]
def phaseRat (i : ℕ) : ℚ := (phaseTape.getD (2*i) 0 : ℚ)/(phaseTape.getD (2*i+1) 1 : ℚ)
def phaseBlocks : List (Phase.Block n) := [.band true (-1) false false (phaseRat 0) [false,true] [true,true] [true,true],.charge (-8/167) 6 true [0,0,(113/100),(-213/100),1] [false,false],.charge 0 2 true [(phaseRat 1),(phaseRat 2),(phaseRat 3),(phaseRat 4),(phaseRat 5),(phaseRat 6),(phaseRat 7),(-30771/16700),1] [false,false],.charge 1 1 false [0,0,(phaseRat 8),(phaseRat 9),(phaseRat 10),(phaseRat 11),(phaseRat 12),(-202452/697225),(-14071/16700),1] [false,false],.charge (113/100) 1 false [0,0,(phaseRat 13),(phaseRat 14),(phaseRat 15),(phaseRat 16),(phaseRat 17),(-7056/27889),(-119/167),1] [false,false]]
def phaseTable : Phase.Table n where
  blocks := phaseBlocks
  labels := ![-2,-4,2,4,3,2]
  samples := ![⟨(phaseRat 18),.left,true⟩,⟨(phaseRat 19),.left,false⟩,⟨(-4/167),.left,false⟩,⟨(1/2),.unit,false⟩,⟨(213/200),.node,false⟩,⟨(213/100),.right,false⟩]
theorem phase_block_0 : (phaseBlocks.get ⟨0,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_1 : (phaseBlocks.get ⟨1,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_2 : (phaseBlocks.get ⟨2,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_3 : (phaseBlocks.get ⟨3,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_block_4 : (phaseBlocks.get ⟨4,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_0 : (phaseTable.samples ⟨0,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_1 : (phaseTable.samples ⟨1,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_2 : (phaseTable.samples ⟨2,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_3 : (phaseTable.samples ⟨3,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_4 : (phaseTable.samples ⟨4,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_5 : (phaseTable.samples ⟨5,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_manifest_check : Phase.manifestCheck family (phaseTable.ranges family)=true := by decide +kernel
theorem phase_computed_plan_check : (phaseTable.plan family boxLo boxHi).check=true := by decide +kernel
theorem phase_order_check : phaseTable.orderCheck family boxLo boxHi=true := by decide +kernel
theorem phase_table_check : phaseTable.check family boxLo boxHi=true := by decide +kernel
#print axioms phase_table_check
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row19
