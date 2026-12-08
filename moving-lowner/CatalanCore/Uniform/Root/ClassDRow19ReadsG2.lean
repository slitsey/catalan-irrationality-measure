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
def r19ReadsG2 : List (LownerArmSide × LownerArmSide) := [
(⟨[((Rat.divInt ((raw_ints% [10714555402930582999369]).headD 0) ((raw_ints% [62318907723742882436250]).headD 0)),(Rat.divInt ((raw_ints% [1081881581823439606452329]).headD 0) ((raw_ints% [664735015719924079320000]).headD 0)))],0⟩,⟨[],0⟩),
(⟨[],0⟩,⟨[],0⟩),
(⟨[],0⟩,⟨[],0⟩),
(⟨[((Rat.divInt ((raw_ints% [1547970075553253542098959021857]).headD 0) ((raw_ints% [1508677294934304902468670315000]).headD 0)),(Rat.divInt ((raw_ints% [794025167537913808748428962707911]).headD 0) ((raw_ints% [325874295705809858933232788040000]).headD 0)))],0⟩,⟨[],0⟩),
(⟨[],0⟩,⟨[((Rat.divInt ((raw_ints% [65895622273775252466298089084441851]).headD 0) ((raw_ints% [217475907980489074447142347595830000]).headD 0)),(Rat.divInt ((raw_ints% [4462734289647676018102853817484992647]).headD 0) ((raw_ints% [2609710895765868893365708171149960000]).headD 0)))],0⟩),
(⟨[],0⟩,⟨[((Rat.divInt ((raw_ints% [111228677383216357585620428366642155809052987]).headD 0) ((raw_ints% [108736603144894390667084265849264072697040000]).headD 0)),(Rat.divInt ((raw_ints% [6356961137778030508854294595850964195287307997]).headD 0) ((raw_ints% [2609678475477465376010022380382337744728960000]).headD 0)))],0⟩),
(⟨[],0⟩,⟨[],0⟩),
(⟨[],0⟩,⟨[],0⟩),
(⟨[((Rat.divInt ((raw_ints% [29674005121272405041662170004657854227848695367849]).headD 0) ((raw_ints% [75057539119125836136515311266491653944886246130000]).headD 0)),(Rat.divInt ((raw_ints% [228335424231790163526514367063750206760566727054371]).headD 0) ((raw_ints% [128670067061358576234026247885414263905519279080000]).headD 0)))],0⟩,⟨[],0⟩),
(⟨[((Rat.divInt ((raw_ints% [6403123469634884376191839116742703753940997002835918327978303]).headD 0) ((raw_ints% [6275060018061162907730737405929892533843839233844969835335000]).headD 0)),(Rat.divInt ((raw_ints% [122214929207694902619060254292629669948135433169646084434158611]).headD 0) ((raw_ints% [50200480144489303261845899247439140270750713870759758682680000]).headD 0)))],0⟩,⟨[],0⟩)
]
set_option profiler true in
set_option profiler.threshold 1 in
theorem r19Reads_g2 :
    r19KeysG2.map (lownerReadWindowKey 19 r19Src) = r19ReadsG2 := by
  decide +kernel
#print axioms r19Reads_g2
end CatalanCore.Uniform.ClassD
