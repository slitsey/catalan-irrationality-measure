module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row14.PhaseData
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row14
open Numbers.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem phase_block_0 : Phase.Block.check family boxLo boxHi (phaseBlocks.get ⟨0,by decide +kernel⟩)=true := by decide +kernel
theorem phase_block_1 : Phase.Block.check family boxLo boxHi (phaseBlocks.get ⟨1,by decide +kernel⟩)=true := by decide +kernel
theorem phase_block_2 : Phase.Block.check family boxLo boxHi (phaseBlocks.get ⟨2,by decide +kernel⟩)=true := by decide +kernel
theorem phase_block_3 : Phase.Block.check family boxLo boxHi (phaseBlocks.get ⟨3,by decide +kernel⟩)=true := by decide +kernel
theorem phase_block_4 : Phase.Block.check family boxLo boxHi (phaseBlocks.get ⟨4,by decide +kernel⟩)=true := by decide +kernel
theorem phase_block_5 : Phase.Block.check family boxLo boxHi (phaseBlocks.get ⟨5,by decide +kernel⟩)=true := by decide +kernel
theorem phase_block_6 : Phase.Block.check family boxLo boxHi (phaseBlocks.get ⟨6,by decide +kernel⟩)=true := by decide +kernel
theorem phase_sample_0 : (phaseTable.samples ⟨0,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_1 : (phaseTable.samples ⟨1,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_2 : (phaseTable.samples ⟨2,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_3 : (phaseTable.samples ⟨3,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_4 : (phaseTable.samples ⟨4,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_5 : (phaseTable.samples ⟨5,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_6 : (phaseTable.samples ⟨6,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_sample_7 : (phaseTable.samples ⟨7,by decide +kernel⟩).check family boxLo boxHi=true := by decide +kernel
theorem phase_manifest_check : Phase.manifestCheck family (phaseTable.ranges family)=true := by decide +kernel
theorem phase_order_check : phaseTable.orderCheck family boxLo boxHi=true := by decide +kernel
theorem phase_taylor_plan_check : (phaseTable.plan family boxLo boxHi).check=true := by decide +kernel
 theorem phase_check : phaseTable.check family boxLo boxHi=true := by
  decide +kernel
#print axioms phase_check
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row14
