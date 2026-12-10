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
def r19ReadsG1 : List (LownerArmSide × LownerArmSide) := [
(⟨[],0⟩,⟨[],0⟩),
(⟨[],0⟩,⟨[((Rat.divInt ((raw_ints% [7627]).headD 0) ((raw_ints% [7332]).headD 0)),(Rat.divInt ((raw_ints% [317761]).headD 0) ((raw_ints% [131976]).headD 0)))],0⟩),
(⟨[((Rat.divInt ((raw_ints% [-114089]).headD 0) ((raw_ints% [283824]).headD 0)),(Rat.divInt ((raw_ints% [64451]).headD 0) ((raw_ints% [47304]).headD 0)))],0⟩,⟨[],0⟩),
(⟨[],0⟩,⟨[],0⟩),
(⟨[],0⟩,⟨[],0⟩),
(⟨[((Rat.divInt ((raw_ints% [61588970117]).headD 0) ((raw_ints% [59515094088]).headD 0)),(Rat.divInt ((raw_ints% [144566066449]).headD 0) ((raw_ints% [59515094088]).headD 0)))],0⟩,⟨[],0⟩),
(⟨[],0⟩,⟨[((Rat.divInt ((raw_ints% [-68185096957]).headD 0) ((raw_ints% [2156754695580]).headD 0)),(Rat.divInt ((raw_ints% [17456398384471]).headD 0) ((raw_ints% [11502691709760]).headD 0)))],0⟩),
(⟨[],0⟩,⟨[],0⟩),
(⟨[],0⟩,⟨[],0⟩),
(⟨[],0⟩,⟨[((Rat.divInt ((raw_ints% [324603890472161767]).headD 0) ((raw_ints% [315157623835881000]).headD 0)),(Rat.divInt ((raw_ints% [3149946978956185652351]).headD 0) ((raw_ints% [1293406888222455624000]).headD 0)))],0⟩)
]
set_option profiler true in
set_option profiler.threshold 1 in
theorem r19Reads_g1 :
    r19KeysG1.map (lownerReadWindowKey 19 r19Src) = r19ReadsG1 := by
  decide +kernel
#print axioms r19Reads_g1
end CatalanCore.Uniform.ClassD
