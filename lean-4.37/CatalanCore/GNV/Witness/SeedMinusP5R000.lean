module

public import CatalanCore.GNV.Witness.SeedMinusTRowsRaw
public import CatalanCore.GNV.Witness.SeedMinusUTData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P5R000

noncomputable def r0Raw : List ℕ := raw_nats% [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r0Word : ℕ := 0x1
theorem r0Len : r0Raw.length = 211 := by decide +kernel
theorem r0Small : r0Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r0Packed : packNat radix (if false then r0Raw.reverse else r0Raw) = r0Word := by
  decide +kernel
noncomputable def r0 : Vec 211 false := ⟨r0Raw, r0Word, r0Len, r0Small, r0Packed⟩

theorem check0 : UTData.cols.map (dotCheck (radix ^ 210) r0) = TRowsRaw.row0 := by
  decide +kernel

noncomputable def r1Raw : List ℕ := raw_nats% [
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r1Word : ℕ := 0x10000000001
theorem r1Len : r1Raw.length = 211 := by decide +kernel
theorem r1Small : r1Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r1Packed : packNat radix (if false then r1Raw.reverse else r1Raw) = r1Word := by
  decide +kernel
noncomputable def r1 : Vec 211 false := ⟨r1Raw, r1Word, r1Len, r1Small, r1Packed⟩

theorem check1 : UTData.cols.map (dotCheck (radix ^ 210) r1) = TRowsRaw.row1 := by
  decide +kernel

noncomputable def r2Raw : List ℕ := raw_nats% [
  0, 87, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r2Word : ℕ := 0x100000000590000000058
theorem r2Len : r2Raw.length = 211 := by decide +kernel
theorem r2Small : r2Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r2Packed : packNat radix (if false then r2Raw.reverse else r2Raw) = r2Word := by
  decide +kernel
noncomputable def r2 : Vec 211 false := ⟨r2Raw, r2Word, r2Len, r2Small, r2Packed⟩

theorem check2 : UTData.cols.map (dotCheck (radix ^ 210) r2) = TRowsRaw.row2 := by
  decide +kernel

noncomputable def r3Raw : List ℕ := raw_nats% [
  0, 494, 180, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r3Word : ℕ := 0x100000000b7000000035900000002a3
theorem r3Len : r3Raw.length = 211 := by decide +kernel
theorem r3Small : r3Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r3Packed : packNat radix (if false then r3Raw.reverse else r3Raw) = r3Word := by
  decide +kernel
noncomputable def r3 : Vec 211 false := ⟨r3Raw, r3Word, r3Len, r3Small, r3Packed⟩

theorem check3 : UTData.cols.map (dotCheck (radix ^ 210) r3) = TRowsRaw.row3 := by
  decide +kernel

noncomputable def r4Raw : List ℕ := raw_nats% [
  0, 342, 1407, 1008, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r4Word : ℕ := 0x100000003f4000000115500000018280000000ac6
theorem r4Len : r4Raw.length = 211 := by decide +kernel
theorem r4Small : r4Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r4Packed : packNat radix (if false then r4Raw.reverse else r4Raw) = r4Word := by
  decide +kernel
noncomputable def r4 : Vec 211 false := ⟨r4Raw, r4Word, r4Len, r4Small, r4Packed⟩

theorem check4 : UTData.cols.map (dotCheck (radix ^ 210) r4) = TRowsRaw.row4 := by
  decide +kernel

noncomputable def r5Raw : List ℕ := raw_nats% [
  0, 717, 834, 128, 469, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r5Word : ℕ := 0x100000001da00000007de0000000fca000000122a0000000865
theorem r5Len : r5Raw.length = 211 := by decide +kernel
theorem r5Small : r5Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r5Packed : packNat radix (if false then r5Raw.reverse else r5Raw) = r5Word := by
  decide +kernel
noncomputable def r5 : Vec 211 false := ⟨r5Raw, r5Word, r5Len, r5Small, r5Packed⟩

theorem check5 : UTData.cols.map (dotCheck (radix ^ 210) r5) = TRowsRaw.row5 := by
  decide +kernel

noncomputable def r6Raw : List ℕ := raw_nats% [
  0, 240, 879, 1321, 395, 501, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r6Word : ℕ := 0x100000001fb0000000b630000001efb0000002fcd00000027440000000d09
theorem r6Len : r6Raw.length = 211 := by decide +kernel
theorem r6Small : r6Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r6Packed : packNat radix (if false then r6Raw.reverse else r6Raw) = r6Word := by
  decide +kernel
noncomputable def r6 : Vec 211 false := ⟨r6Raw, r6Word, r6Len, r6Small, r6Packed⟩

theorem check6 : UTData.cols.map (dotCheck (radix ^ 210) r6) = TRowsRaw.row6 := by
  decide +kernel

noncomputable def r7Raw : List ℕ := raw_nats% [
  0, 139, 521, 190, 312, 1132, 881, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r7Word : ℕ := 0x1000000037800000019270000004b1600000076cd0000006b7f00000036800000000c68
theorem r7Len : r7Raw.length = 211 := by decide +kernel
theorem r7Small : r7Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r7Packed : packNat radix (if false then r7Raw.reverse else r7Raw) = r7Word := by
  decide +kernel
noncomputable def r7 : Vec 211 false := ⟨r7Raw, r7Word, r7Len, r7Small, r7Packed⟩

theorem check7 : UTData.cols.map (dotCheck (radix ^ 210) r7) = TRowsRaw.row7 := by
  decide +kernel

noncomputable def r8Raw : List ℕ := raw_nats% [
  0, 323, 906, 1306, 634, 1106, 901, 1150, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r8Word : ℕ := 0x10000000486000000231300000077fe000000ea5f0000011e0c000000e0250000006bbf00000018b7
theorem r8Len : r8Raw.length = 211 := by decide +kernel
theorem r8Small : r8Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r8Packed : packNat radix (if false then r8Raw.reverse else r8Raw) = r8Word := by
  decide +kernel
noncomputable def r8 : Vec 211 false := ⟨r8Raw, r8Word, r8Len, r8Small, r8Packed⟩

theorem check8 : UTData.cols.map (dotCheck (radix ^ 210) r8) = TRowsRaw.row8 := by
  decide +kernel

noncomputable def r9Raw : List ℕ := raw_nats% [
  0, 97, 1033, 212, 288, 1227, 408, 1023, 931, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r9Word : ℕ := 0x100000003ac000000213b00000083b90000012e6c000001bbec000001acfb0000010efe0000006a100000001464
theorem r9Len : r9Raw.length = 211 := by decide +kernel
theorem r9Small : r9Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r9Packed : packNat radix (if false then r9Raw.reverse else r9Raw) = r9Word := by
  decide +kernel
noncomputable def r9 : Vec 211 false := ⟨r9Raw, r9Word, r9Len, r9Small, r9Packed⟩

theorem check9 : UTData.cols.map (dotCheck (radix ^ 210) r9) = TRowsRaw.row9 := by
  decide +kernel

noncomputable def r10Raw : List ℕ := raw_nats% [
  0, 547, 407, 84, 1191, 901, 615, 108, 1079, 482, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r10Word : ℕ := 0x100000001ec000000155600000066640000011a59000001f50b0000025e25000001ff9a000001288d0000006e940000001527
theorem r10Len : r10Raw.length = 211 := by decide +kernel
theorem r10Small : r10Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r10Packed : packNat radix (if false then r10Raw.reverse else r10Raw) = r10Word := by
  decide +kernel
noncomputable def r10 : Vec 211 false := ⟨r10Raw, r10Word, r10Len, r10Small, r10Packed⟩

theorem check10 : UTData.cols.map (dotCheck (radix ^ 210) r10) = TRowsRaw.row10 := by
  decide +kernel

noncomputable def r11Raw : List ℕ := raw_nats% [
  0, 616, 1026, 522, 864, 1225, 451, 654, 590, 778, 595, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r11Word : ℕ := 0x1000000025e0000001a7f00000086e40000019a980000033d59000004907f00000498c400000353ef000001b50b000000977e0000001c9a
theorem r11Len : r11Raw.length = 211 := by decide +kernel
theorem r11Small : r11Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r11Packed : packNat radix (if false then r11Raw.reverse else r11Raw) = r11Word := by
  decide +kernel
noncomputable def r11 : Vec 211 false := ⟨r11Raw, r11Word, r11Len, r11Small, r11Packed⟩

theorem check11 : UTData.cols.map (dotCheck (radix ^ 210) r11) = TRowsRaw.row11 := by
  decide +kernel

noncomputable def r12Raw : List ℕ := raw_nats% [
  0, 250, 874, 1361, 713, 297, 611, 465, 1404, 900, 714, 292, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r12Word : ℕ := 0x100000001300000000f980000005f0000000160c500000376710000062c42000007f4a00000076ae1000004f18e0000024e3f000000b7bb0000001eca
theorem r12Len : r12Raw.length = 211 := by decide +kernel
theorem r12Small : r12Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r12Packed : packNat radix (if false then r12Raw.reverse else r12Raw) = r12Word := by
  decide +kernel
noncomputable def r12 : Vec 211 false := ⟨r12Raw, r12Word, r12Len, r12Small, r12Packed⟩

theorem check12 : UTData.cols.map (dotCheck (radix ^ 210) r12) = TRowsRaw.row12 := by
  decide +kernel

noncomputable def r13Raw : List ℕ := raw_nats% [
  0, 737, 429, 280, 402, 403, 566, 1049, 288, 477, 1097, 477, 483, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r13Word : ℕ := 0x100000001f000000018cf000000966c0000023511000005b11f00000a964300000e91a900000efeab00000b870800000684200000029c0e000000b16c0000001a21
theorem r13Len : r13Raw.length = 211 := by decide +kernel
theorem r13Small : r13Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r13Packed : packNat radix (if false then r13Raw.reverse else r13Raw) = r13Word := by
  decide +kernel
noncomputable def r13 : Vec 211 false := ⟨r13Raw, r13Word, r13Len, r13Small, r13Packed⟩

theorem check13 : UTData.cols.map (dotCheck (radix ^ 210) r13) = TRowsRaw.row13 := by
  decide +kernel

noncomputable def r14Raw : List ℕ := raw_nats% [
  0, 466, 889, 232, 988, 1313, 345, 1152, 802, 826, 1054, 941, 292, 98, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r14Word : ℕ := 0x10000000070000000067900000030a5000000e93a0000030b0900000764f800000d627a00001244fe000012dd5100000ea8e900000870f70000037c2a000000f69400000024b7
theorem r14Len : r14Raw.length = 211 := by decide +kernel
theorem r14Small : r14Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r14Packed : packNat radix (if false then r14Raw.reverse else r14Raw) = r14Word := by
  decide +kernel
noncomputable def r14 : Vec 211 false := ⟨r14Raw, r14Word, r14Len, r14Small, r14Packed⟩

theorem check14 : UTData.cols.map (dotCheck (radix ^ 210) r14) = TRowsRaw.row14 := by
  decide +kernel

noncomputable def r15Raw : List ℕ := raw_nats% [
  0, 327, 414, 779, 1297, 1262, 1253, 1208, 655, 756, 976, 1086, 1230, 644, 100, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r15Word : ℕ := 0x1000000007300000008650000004ad500000195a3000005d1cd00000f5baf00001e22c600002cd4cf0000330b1600002c8e1700001da95f00000edcec00000573130000015cad0000002ed4
theorem r15Len : r15Raw.length = 211 := by decide +kernel
theorem r15Small : r15Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r15Packed : packNat radix (if false then r15Raw.reverse else r15Raw) = r15Word := by
  decide +kernel
noncomputable def r15 : Vec 211 false := ⟨r15Raw, r15Word, r15Len, r15Small, r15Packed⟩

theorem check15 : UTData.cols.map (dotCheck (radix ^ 210) r15) = TRowsRaw.row15 := by
  decide +kernel

noncomputable def r16Raw : List ℕ := raw_nats% [
  0, 306, 411, 1187, 986, 688, 739, 753, 1042, 637, 384, 1003, 386, 1393, 288, 31, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r16Word : ℕ := 0x1000000002f00000003690000002418000000ecd40000040e4c00000c956800001cbe5000003199c6000041ae9400004341f70000354993000020716a00000ef1c4000005109c000001309600000027fb
theorem r16Len : r16Raw.length = 211 := by decide +kernel
theorem r16Small : r16Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r16Packed : packNat radix (if false then r16Raw.reverse else r16Raw) = r16Word := by
  decide +kernel
noncomputable def r16 : Vec 211 false := ⟨r16Raw, r16Word, r16Len, r16Small, r16Packed⟩

theorem check16 : UTData.cols.map (dotCheck (radix ^ 210) r16) = TRowsRaw.row16 := by
  decide +kernel

noncomputable def r17Raw : List ℕ := raw_nats% [
  0, 998, 491, 772, 769, 921, 909, 1357, 1113, 399, 1022, 496, 284, 821, 1287, 854, 529, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r17Word : ℕ := 0x1000000022200000024ee00000131b10000063659000016ab2c00003d6b5000007fb1ad0000cfbce400010b5fc800011190c70000de70bb00008f0819000048047c00001bed9d000008193a000001a7cb00000032df
theorem r17Len : r17Raw.length = 211 := by decide +kernel
theorem r17Small : r17Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r17Packed : packNat radix (if false then r17Raw.reverse else r17Raw) = r17Word := by
  decide +kernel
noncomputable def r17 : Vec 211 false := ⟨r17Raw, r17Word, r17Len, r17Small, r17Packed⟩

theorem check17 : UTData.cols.map (dotCheck (radix ^ 210) r17) = TRowsRaw.row17 := by
  decide +kernel

noncomputable def r18Raw : List ℕ := raw_nats% [
  0, 853, 855, 751, 984, 1250, 359, 797, 850, 973, 275, 1111, 774, 691, 376, 532, 1405, 104, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r18Word : ℕ := 0x1000000007a0000000cfe0000009454000003d370000010db3f0000357c6100007feb4d0000ed510000015bd1950001972ce000017eba77000120e1a20000ae2ce2000052ec3700001e908300000873a9000001a9f4000000328d
theorem r18Len : r18Raw.length = 211 := by decide +kernel
theorem r18Small : r18Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r18Packed : packNat radix (if false then r18Raw.reverse else r18Raw) = r18Word := by
  decide +kernel
noncomputable def r18 : Vec 211 false := ⟨r18Raw, r18Word, r18Len, r18Small, r18Packed⟩

theorem check18 : UTData.cols.map (dotCheck (radix ^ 210) r18) = TRowsRaw.row18 := by
  decide +kernel

noncomputable def r19Raw : List ℕ := raw_nats% [
  0, 252, 183, 778, 645, 723, 747, 515, 987, 1046, 422, 320, 1402, 528, 450, 578, 560, 1027, 116, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r19Word : ℕ := 0x100000000870000000cd60000008f80000003c7be0000116a1400003ab0fe000096e9f60001302d200001e9309c00027ae20400029d1f3900023dcac500018f6ed40000e028c2000064201e000022d9b00000091ea2000001ab9c0000002c10
theorem r19Len : r19Raw.length = 211 := by decide +kernel
theorem r19Small : r19Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r19Packed : packNat radix (if false then r19Raw.reverse else r19Raw) = r19Word := by
  decide +kernel
noncomputable def r19 : Vec 211 false := ⟨r19Raw, r19Word, r19Len, r19Small, r19Packed⟩

theorem check19 : UTData.cols.map (dotCheck (radix ^ 210) r19) = TRowsRaw.row19 := by
  decide +kernel

noncomputable def r20Raw : List ℕ := raw_nats% [
  0, 992, 201, 376, 716, 126, 647, 1383, 980, 1359, 1053, 1160, 64, 355, 238, 1198, 564, 1242, 1207, 837, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r20Word : ℕ := 0x1000000035900000043940000028d4300000f992700004380520000dba78000022d66c100046902dd00073cd70e0009b6612f000ab4ff060009b47013000736ac3500045eef3a0002237f900000d56d4e000040f6c600000ee8e400000266e4000000396b
theorem r20Len : r20Raw.length = 211 := by decide +kernel
theorem r20Small : r20Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r20Packed : packNat radix (if false then r20Raw.reverse else r20Raw) = r20Word := by
  decide +kernel
noncomputable def r20 : Vec 211 false := ⟨r20Raw, r20Word, r20Len, r20Small, r20Packed⟩

theorem check20 : UTData.cols.map (dotCheck (radix ^ 210) r20) = TRowsRaw.row20 := by
  decide +kernel

noncomputable def r21Raw : List ℕ := raw_nats% [
  0, 222, 491, 262, 440, 787, 179, 249, 758, 544, 525, 244, 709, 1060, 29, 1345, 618, 908, 337, 56, 604, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r21Word : ℕ := 0x10000000271000000303a000001caf300000ad9b700002ed2c0000099480900018b87e80003393a8d00058879dd0007e7d005000978875500098bf10b0008187c580005c0bf64000365ee700001a58fa40000a4500f000032046800000b5cc7000001c8540000002880
theorem r21Len : r21Raw.length = 211 := by decide +kernel
theorem r21Small : r21Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r21Packed : packNat radix (if false then r21Raw.reverse else r21Raw) = r21Word := by
  decide +kernel
noncomputable def r21 : Vec 211 false := ⟨r21Raw, r21Word, r21Len, r21Small, r21Packed⟩

theorem check21 : UTData.cols.map (dotCheck (radix ^ 210) r21) = TRowsRaw.row21 := by
  decide +kernel

noncomputable def r22Raw : List ℕ := raw_nats% [
  0, 574, 720, 842, 23, 1045, 1232, 121, 1004, 1306, 235, 1033, 1165, 491, 219, 1187, 123, 437, 520, 1099, 638, 902, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r22Word : ℕ := 0x1000000039c0000004d63000003201300001497dc000060e41a000159f4b40003ccd26700089eeeb6001008d2d80018b74ba4001fc9e78400223d552a001eea30bd00175cd6b0000eb7bf5c0007ad4e9c0003485e9800012267b800004f6cb2000010a08d000002815f0000003a45
theorem r22Len : r22Raw.length = 211 := by decide +kernel
theorem r22Small : r22Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r22Packed : packNat radix (if false then r22Raw.reverse else r22Raw) = r22Word := by
  decide +kernel
noncomputable def r22 : Vec 211 false := ⟨r22Raw, r22Word, r22Len, r22Small, r22Packed⟩

theorem check22 : UTData.cols.map (dotCheck (radix ^ 210) r22) = TRowsRaw.row22 := by
  decide +kernel

noncomputable def r23Raw : List ℕ := raw_nats% [
  0, 1157, 1209, 1004, 105, 1022, 538, 666, 833, 1101, 24, 1074, 715, 167, 433, 1204, 646, 856, 149, 1419, 584, 1316, 244, 1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r23Word : ℕ := 0x1000000010b0000001b19000001515300000a491a0000388feb0000e9aeda0002f2e3f30007a5fbba0010387583001c7bfccf0029c5fdd300336fe9c00035522e59002e8ac5da002220c7b30014eab0f3000aa061ba00046b8e9600017a98e9000063537c000013ad7b000002c9d90000004053
theorem r23Len : r23Raw.length = 211 := by decide +kernel
theorem r23Small : r23Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r23Packed : packNat radix (if false then r23Raw.reverse else r23Raw) = r23Word := by
  decide +kernel
noncomputable def r23 : Vec 211 false := ⟨r23Raw, r23Word, r23Len, r23Small, r23Packed⟩

theorem check23 : UTData.cols.map (dotCheck (radix ^ 210) r23) = TRowsRaw.row23 := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P5R000
