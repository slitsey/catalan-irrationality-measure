module
public import CatalanCore.Uniform.Root.ClassDRow19ReadsData
import all CatalanCore.Uniform.Root.ClassDRow19ReadsData
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR
def r19ReadsG0 : List (LownerArmSide × LownerArmSide) := [
(⟨[((Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)))],1⟩,⟨[((Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)))],1⟩),
(⟨[],0⟩,⟨[((Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)))],1⟩),
(⟨[],0⟩,⟨[((Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)),(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)))],0⟩),
(⟨[],0⟩,⟨[],0⟩),
(⟨[((Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)))],1⟩,⟨[],0⟩),
(⟨[],0⟩,⟨[],0⟩),
(⟨[],0⟩,⟨[],0⟩),
(⟨[((Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [24]).headD 0)),(Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [3]).headD 0)))],0⟩,⟨[],0⟩),
(⟨[],0⟩,⟨[((Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [8]).headD 0)),(Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [8]).headD 0)))],0⟩),
(⟨[],0⟩,⟨[],0⟩)
]
set_option profiler true in
set_option profiler.threshold 1 in
theorem r19Reads_g0 :
    r19KeysG0.map (lownerReadWindowKey 19 r19Src) = r19ReadsG0 := by
  decide +kernel
#print axioms r19Reads_g0
end CatalanCore.Uniform.ClassD
