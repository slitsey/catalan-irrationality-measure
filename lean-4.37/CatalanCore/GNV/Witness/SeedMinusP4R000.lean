module

public import CatalanCore.GNV.Witness.SeedMinusBRows000
public import CatalanCore.GNV.Witness.SeedMinusUBData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P4R000

noncomputable def r0Raw : List ℕ := raw_nats% [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r0Word : ℕ := 0x1
theorem r0Len : r0Raw.length = 232 := by decide +kernel
theorem r0Small : r0Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r0Packed : packNat radix (if false then r0Raw.reverse else r0Raw) = r0Word := by
  decide +kernel
noncomputable def r0 : Vec 232 false := ⟨r0Raw, r0Word, r0Len, r0Small, r0Packed⟩

theorem check0 : UBData.cols.map (dotCheck (radix ^ 231) r0) = BRows000.r0Raw := by
  decide +kernel

noncomputable def r1Raw : List ℕ := raw_nats% [
  79, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r1Word : ℕ := 0x10000000050
theorem r1Len : r1Raw.length = 232 := by decide +kernel
theorem r1Small : r1Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r1Packed : packNat radix (if false then r1Raw.reverse else r1Raw) = r1Word := by
  decide +kernel
noncomputable def r1 : Vec 232 false := ⟨r1Raw, r1Word, r1Len, r1Small, r1Packed⟩

theorem check1 : UBData.cols.map (dotCheck (radix ^ 231) r1) = BRows000.r1Raw := by
  decide +kernel

noncomputable def r2Raw : List ℕ := raw_nats% [
  145, 926, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r2Word : ℕ := 0x100000003a00000000430
theorem r2Len : r2Raw.length = 232 := by decide +kernel
theorem r2Small : r2Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r2Packed : packNat radix (if false then r2Raw.reverse else r2Raw) = r2Word := by
  decide +kernel
noncomputable def r2 : Vec 232 false := ⟨r2Raw, r2Word, r2Len, r2Small, r2Packed⟩

theorem check2 : UBData.cols.map (dotCheck (radix ^ 231) r2) = BRows000.r2Raw := by
  decide +kernel

noncomputable def r3Raw : List ℕ := raw_nats% [
  1243, 272, 1083, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r3Word : ℕ := 0x1000000043e00000009890000000a27
theorem r3Len : r3Raw.length = 232 := by decide +kernel
theorem r3Small : r3Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r3Packed : packNat radix (if false then r3Raw.reverse else r3Raw) = r3Word := by
  decide +kernel
noncomputable def r3 : Vec 232 false := ⟨r3Raw, r3Word, r3Len, r3Small, r3Packed⟩

theorem check3 : UBData.cols.map (dotCheck (radix ^ 231) r3) = BRows000.r3Raw := by
  decide +kernel

noncomputable def r4Raw : List ℕ := raw_nats% [
  1132, 1236, 222, 249, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r4Word : ℕ := 0x100000000fd00000003cf000000097f0000000b18
theorem r4Len : r4Raw.length = 232 := by decide +kernel
theorem r4Small : r4Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r4Packed : packNat radix (if false then r4Raw.reverse else r4Raw) = r4Word := by
  decide +kernel
noncomputable def r4 : Vec 232 false := ⟨r4Raw, r4Word, r4Len, r4Small, r4Packed⟩

theorem check4 : UBData.cols.map (dotCheck (radix ^ 231) r4) = BRows000.r4Raw := by
  decide +kernel

noncomputable def r5Raw : List ℕ := raw_nats% [
  392, 1334, 1043, 1195, 1346, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r5Word : ℕ := 0x1000000054700000019bd00000031aa000000306a00000014bf
theorem r5Len : r5Raw.length = 232 := by decide +kernel
theorem r5Small : r5Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r5Packed : packNat radix (if false then r5Raw.reverse else r5Raw) = r5Word := by
  decide +kernel
noncomputable def r5 : Vec 232 false := ⟨r5Raw, r5Word, r5Len, r5Small, r5Packed⟩

theorem check5 : UBData.cols.map (dotCheck (radix ^ 231) r5) = BRows000.r5Raw := by
  decide +kernel

noncomputable def r6Raw : List ℕ := raw_nats% [
  102, 199, 544, 1411, 733, 621, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r6Word : ℕ := 0x100000002730000000f0d000000294d0000003c280000002d2b0000000e1b
theorem r6Len : r6Raw.length = 232 := by decide +kernel
theorem r6Small : r6Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r6Packed : packNat radix (if false then r6Raw.reverse else r6Raw) = r6Word := by
  decide +kernel
noncomputable def r6 : Vec 232 false := ⟨r6Raw, r6Word, r6Len, r6Small, r6Packed⟩

theorem check6 : UBData.cols.map (dotCheck (radix ^ 231) r6) = BRows000.r6Raw := by
  decide +kernel

noncomputable def r7Raw : List ℕ := raw_nats% [
  921, 77, 281, 479, 797, 739, 641, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r7Word : ℕ := 0x1000000028800000011fe000000373e0000005d680000005be6000000320c0000000f60
theorem r7Len : r7Raw.length = 232 := by decide +kernel
theorem r7Small : r7Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r7Packed : packNat radix (if false then r7Raw.reverse else r7Raw) = r7Word := by
  decide +kernel
noncomputable def r7 : Vec 232 false := ⟨r7Raw, r7Word, r7Len, r7Small, r7Packed⟩

theorem check7 : UBData.cols.map (dotCheck (radix ^ 231) r7) = BRows000.r7Raw := by
  decide +kernel

noncomputable def r8Raw : List ℕ := raw_nats% [
  28, 551, 434, 753, 741, 832, 1096, 971, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r8Word : ℕ := 0x100000003d30000001ef10000006ccf000000d864000001099e000000cc5e0000005e77000000151f
theorem r8Len : r8Raw.length = 232 := by decide +kernel
theorem r8Small : r8Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r8Packed : packNat radix (if false then r8Raw.reverse else r8Raw) = r8Word := by
  decide +kernel
noncomputable def r8 : Vec 232 false := ⟨r8Raw, r8Word, r8Len, r8Small, r8Packed⟩

theorem check8 : UBData.cols.map (dotCheck (radix ^ 231) r8) = BRows000.r8Raw := by
  decide +kernel

noncomputable def r9Raw : List ℕ := raw_nats% [
  1297, 520, 1338, 278, 146, 1354, 716, 665, 1306, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r9Word : ℕ := 0x100000005230000002b8d000000a4270000016acd000002057d000001e921000001304900000078480000001dc5
theorem r9Len : r9Raw.length = 232 := by decide +kernel
theorem r9Small : r9Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r9Packed : packNat radix (if false then r9Raw.reverse else r9Raw) = r9Word := by
  decide +kernel
noncomputable def r9 : Vec 232 false := ⟨r9Raw, r9Word, r9Len, r9Small, r9Packed⟩

theorem check9 : UBData.cols.map (dotCheck (radix ^ 231) r9) = BRows000.r9Raw := by
  decide +kernel

noncomputable def r10Raw : List ℕ := raw_nats% [
  667, 476, 218, 1316, 486, 1029, 8, 1423, 960, 1044, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r10Word : ℕ := 0x1000000041e00000028a1000000b6d7000001e7530000034dc4000003e22e0000032123000001b50c00000098840000001dcc
theorem r10Len : r10Raw.length = 232 := by decide +kernel
theorem r10Small : r10Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r10Packed : packNat radix (if false then r10Raw.reverse else r10Raw) = r10Word := by
  decide +kernel
noncomputable def r10 : Vec 232 false := ⟨r10Raw, r10Word, r10Len, r10Small, r10Packed⟩

theorem check10 : UBData.cols.map (dotCheck (radix ^ 231) r10) = BRows000.r10Raw := by
  decide +kernel

noncomputable def r11Raw : List ℕ := raw_nats% [
  509, 680, 184, 1347, 485, 678, 525, 1009, 40, 184, 1201, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r11Word : ℕ := 0x100000004bc0000002fd9000000da62000002535300000439640000056513000004f7d50000035307000001997700000087450000001abb
theorem r11Len : r11Raw.length = 232 := by decide +kernel
theorem r11Small : r11Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r11Packed : packNat radix (if false then r11Raw.reverse else r11Raw) = r11Word := by
  decide +kernel
noncomputable def r11 : Vec 232 false := ⟨r11Raw, r11Word, r11Len, r11Small, r11Packed⟩

theorem check11 : UBData.cols.map (dotCheck (radix ^ 231) r11) = BRows000.r11Raw := by
  decide +kernel

noncomputable def r12Raw : List ℕ := raw_nats% [
  546, 36, 1380, 100, 188, 627, 352, 1131, 1036, 911, 230, 63, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r12Word : ℕ := 0x1000000004b00000003dd0000001af0000000770b0000016505000002ee8300000461ae000004a7b700000374c6000001bc820000008e9800000019c9
theorem r12Len : r12Raw.length = 232 := by decide +kernel
theorem r12Small : r12Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r12Packed : packNat radix (if false then r12Raw.reverse else r12Raw) = r12Word := by
  decide +kernel
noncomputable def r12 : Vec 232 false := ⟨r12Raw, r12Word, r12Len, r12Small, r12Packed⟩

theorem check12 : UBData.cols.map (dotCheck (radix ^ 231) r12) = BRows000.r12Raw := by
  decide +kernel

noncomputable def r13Raw : List ℕ := raw_nats% [
  1345, 366, 1054, 124, 815, 144, 216, 262, 1382, 654, 1350, 894, 313, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r13Word : ℕ := 0x1000000014600000012780000007d800000020723000005ac2600000b50760000108702000011d6fd00000e261b000008139200000331f2000000d2f100000022d8
theorem r13Len : r13Raw.length = 232 := by decide +kernel
theorem r13Small : r13Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r13Packed : packNat radix (if false then r13Raw.reverse else r13Raw) = r13Word := by
  decide +kernel
noncomputable def r13 : Vec 232 false := ⟨r13Raw, r13Word, r13Len, r13Small, r13Packed⟩

theorem check13 : UBData.cols.map (dotCheck (radix ^ 231) r13) = BRows000.r13Raw := by
  decide +kernel

noncomputable def r14Raw : List ℕ := raw_nats% [
  32, 720, 226, 573, 972, 502, 310, 694, 876, 1331, 1155, 1306, 324, 444, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r14Word : ℕ := 0x100000001ca000000182b0000009cfe000002841a000007413d00000f7d5b000019222600001f4e7900001de11800001592bb00000b7f8d00000456d900000113b800000024fa
theorem r14Len : r14Raw.length = 232 := by decide +kernel
theorem r14Small : r14Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r14Packed : packNat radix (if false then r14Raw.reverse else r14Raw) = r14Word := by
  decide +kernel
noncomputable def r14 : Vec 232 false := ⟨r14Raw, r14Word, r14Len, r14Small, r14Packed⟩

theorem check14 : UBData.cols.map (dotCheck (radix ^ 231) r14) = BRows000.r14Raw := by
  decide +kernel

noncomputable def r15Raw : List ℕ := raw_nats% [
  524, 321, 154, 290, 1112, 1156, 747, 986, 1383, 916, 554, 1145, 1147, 855, 938, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r15Word : ℕ := 0x100000003b9000000370c0000017f1b00000679cc00001375ba00002af7e9000047f18100005cef7300005d5862000048e61600002bebd00000140dfe000006b16300000181140000002fc5
theorem r15Len : r15Raw.length = 232 := by decide +kernel
theorem r15Small : r15Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r15Packed : packNat radix (if false then r15Raw.reverse else r15Raw) = r15Word := by
  decide +kernel
noncomputable def r15 : Vec 232 false := ⟨r15Raw, r15Word, r15Len, r15Small, r15Packed⟩

theorem check15 : UBData.cols.map (dotCheck (radix ^ 231) r15) = BRows000.r15Raw := by
  decide +kernel

noncomputable def r16Raw : List ℕ := raw_nats% [
  399, 306, 1098, 986, 687, 232, 611, 1386, 621, 1035, 373, 966, 77, 904, 629, 815, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r16Word : ℕ := 0x1000000033f00000032ae0000017665000006bd71000015a3d900003343db00005ca2b800008237c400008ff3ef00007db24d00005693fd00002eacdf0000135afb000005fab40000014c6a0000002b76
theorem r16Len : r16Raw.length = 232 := by decide +kernel
theorem r16Small : r16Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r16Packed : packNat radix (if false then r16Raw.reverse else r16Raw) = r16Word := by
  decide +kernel
noncomputable def r16 : Vec 232 false := ⟨r16Raw, r16Word, r16Len, r16Small, r16Packed⟩

theorem check16 : UBData.cols.map (dotCheck (radix ^ 231) r16) = BRows000.r16Raw := by
  decide +kernel

noncomputable def r17Raw : List ℕ := raw_nats% [
  1249, 1172, 1131, 451, 237, 829, 203, 838, 952, 811, 1417, 1418, 1386, 402, 1376, 21, 681, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r17Word : ℕ := 0x100000002ba0000002b2d000001487b000006306b00001529ef000036695f00006ce61e0000ad57800000de40610000e6e0cd0000c233300000833dd0000046133200001cb32c000008957b000001bd4d00000038ef
theorem r17Len : r17Raw.length = 232 := by decide +kernel
theorem r17Small : r17Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r17Packed : packNat radix (if false then r17Raw.reverse else r17Raw) = r17Word := by
  decide +kernel
noncomputable def r17 : Vec 232 false := ⟨r17Raw, r17Word, r17Len, r17Small, r17Packed⟩

theorem check17 : UBData.cols.map (dotCheck (radix ^ 231) r17) = BRows000.r17Raw := by
  decide +kernel

noncomputable def r18Raw : List ℕ := raw_nats% [
  11, 555, 915, 1365, 87, 903, 1162, 94, 781, 47, 978, 689, 1406, 788, 625, 909, 932, 1229, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r18Word : ℕ := 0x100000004df00000055da000002cde500000eb910000036542b00009590f800013e4d3600021771bf0002d1e093000311fe770002b4e0b30001ed2ece000119079a00007e2bf000002b7dc100000b109c000001f54700000034a5
theorem r18Len : r18Raw.length = 232 := by decide +kernel
theorem r18Small : r18Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r18Packed : packNat radix (if false then r18Raw.reverse else r18Raw) = r18Word := by
  decide +kernel
noncomputable def r18 : Vec 232 false := ⟨r18Raw, r18Word, r18Len, r18Small, r18Packed⟩

theorem check18 : UBData.cols.map (dotCheck (radix ^ 231) r18) = BRows000.r18Raw := by
  decide +kernel

noncomputable def r19Raw : List ℕ := raw_nats% [
  899, 1063, 415, 537, 1168, 1186, 711, 1325, 322, 652, 72, 137, 806, 442, 189, 37, 165, 949, 1273, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r19Word : ℕ := 0x1000000050c0000005de20000033c44000011eb71000045c6c80000cad29d0001c82bea00032c059800048882e700053eea200004ef1a990003c56fe200025520d800012860ba0000749bae000023d5f100000878c70000018153000000303d
theorem r19Len : r19Raw.length = 232 := by decide +kernel
theorem r19Small : r19Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r19Packed : packNat radix (if false then r19Raw.reverse else r19Raw) = r19Word := by
  decide +kernel
noncomputable def r19 : Vec 232 false := ⟨r19Raw, r19Word, r19Len, r19Small, r19Packed⟩

theorem check19 : UBData.cols.map (dotCheck (radix ^ 231) r19) = BRows000.r19Raw := by
  decide +kernel

noncomputable def r20Raw : List ℕ := raw_nats% [
  244, 910, 1106, 816, 317, 1085, 444, 285, 599, 24, 323, 1356, 228, 179, 1254, 1035, 615, 850, 563, 839, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r20Word : ℕ := 0x1000000035b00000041360000025fc900000e060000003acc270000b9f19b0001cc300e000390c6d00005c1de0f0007a493a4000862c9d400079d7dda0005b57d8e00038267a60001bf76e80000b134dc0000363cdb00000c4f2b000001f65d0000003311
theorem r20Len : r20Raw.length = 232 := by decide +kernel
theorem r20Small : r20Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r20Packed : packNat radix (if false then r20Raw.reverse else r20Raw) = r20Word := by
  decide +kernel
noncomputable def r20 : Vec 232 false := ⟨r20Raw, r20Word, r20Len, r20Small, r20Packed⟩

theorem check20 : UBData.cols.map (dotCheck (radix ^ 231) r20) = BRows000.r20Raw := by
  decide +kernel

noncomputable def r21Raw : List ℕ := raw_nats% [
  928, 183, 544, 55, 1351, 1092, 285, 999, 1137, 668, 1174, 934, 67, 1364, 813, 316, 1299, 1383, 301, 754, 1065, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r21Word : ℕ := 0x1000000043e00000056f800000354c3000014b02c00005b46430001304fa400031c4c0d00068c630c000b46cf9a00100f1332001309ce490012d8e0e4000f93b397000ab61257000615dd350002d32f9400010dd38d00004efa7600001176f5000002b7df0000004149
theorem r21Len : r21Raw.length = 232 := by decide +kernel
theorem r21Small : r21Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r21Packed : packNat radix (if false then r21Raw.reverse else r21Raw) = r21Word := by
  decide +kernel
noncomputable def r21 : Vec 232 false := ⟨r21Raw, r21Word, r21Len, r21Small, r21Packed⟩

theorem check21 : UBData.cols.map (dotCheck (radix ^ 231) r21) = BRows000.r21Raw := by
  decide +kernel

noncomputable def r22Raw : List ℕ := raw_nats% [
  727, 265, 867, 650, 1396, 171, 316, 106, 769, 403, 483, 200, 330, 717, 935, 526, 482, 628, 711, 1021, 116, 509, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r22Word : ℕ := 0x100000002130000002b1c000001b49b00000b15a3000033c5bc0000b8af8c00020a2a3a0004ae7c830008dce177000dfbe55a0012820e5a00149d63540013556970000f3c1cbb000a09466800057b0b54000272eb390000e0cff900003edf6100000d28f0000001f2e00000003029
theorem r22Len : r22Raw.length = 232 := by decide +kernel
theorem r22Small : r22Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r22Packed : packNat radix (if false then r22Raw.reverse else r22Raw) = r22Word := by
  decide +kernel
noncomputable def r22 : Vec 232 false := ⟨r22Raw, r22Word, r22Len, r22Small, r22Packed⟩

theorem check22 : UBData.cols.map (dotCheck (radix ^ 231) r22) = BRows000.r22Raw := by
  decide +kernel

noncomputable def r23Raw : List ℕ := raw_nats% [
  538, 1196, 1279, 1011, 772, 390, 22, 984, 755, 386, 375, 1414, 859, 1179, 899, 209, 1242, 149, 1382, 109, 140, 105, 710, 1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r23Word : ℕ := 0x100000002dd0000003e6a00000290be000011332e0000525a0a00012b86d000035bed4e0007cf70ef000ef9a0080017fc60720020650976002521a8b5002444c86f001e3e8952001585ca38000d082b640006ac58bf0002dc17f60001021408000048c4e000000fb0870000026d2b0000003eea
theorem r23Len : r23Raw.length = 232 := by decide +kernel
theorem r23Small : r23Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r23Packed : packNat radix (if false then r23Raw.reverse else r23Raw) = r23Word := by
  decide +kernel
noncomputable def r23 : Vec 232 false := ⟨r23Raw, r23Word, r23Len, r23Small, r23Packed⟩

theorem check23 : UBData.cols.map (dotCheck (radix ^ 231) r23) = BRows000.r23Raw := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P4R000
