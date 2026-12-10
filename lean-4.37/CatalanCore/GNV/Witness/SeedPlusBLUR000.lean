module

public import CatalanCore.GNV.Witness.SeedPlusBridge
public import CatalanCore.GNV.Witness.SeedPlusBLUCols
public import CatalanCore.GNV.Witness.SeedPlusSolveR000
public import CatalanCore.GNV.Witness.SeedPlusSolveR024
public import CatalanCore.GNV.Witness.SeedPlusSolveR048
public import CatalanCore.GNV.Witness.SeedPlusSolveR072
public import CatalanCore.GNV.Witness.SeedPlusSolveR096
public import CatalanCore.GNV.Witness.SeedPlusSolveR120
public import CatalanCore.GNV.Witness.SeedPlusSolveR144
public import CatalanCore.GNV.Witness.SeedPlusSolveR168
public import CatalanCore.GNV.Witness.SeedPlusSolveR192
public import CatalanCore.GNV.Witness.SeedPlusSolveR216

@[expose] public section

open CatalanCore.GNV.Witness.SeedMinus CatalanCore.GNV.Witness.SeedPlus
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option profiler true
set_option profiler.threshold 1

namespace CatalanCore.GNV.Witness.SeedPlus.BLUR000

noncomputable def a0Raw : List Nat := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a0Len : a0Raw.length = 232 := by decide +kernel
theorem a0Small : a0Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a0Packed : packNat radix (if false then a0Raw.reverse else a0Raw) = 0x1 := by decide +kernel
noncomputable def a0 : Vec 232 false := ⟨a0Raw, 0x1, a0Len, a0Small, a0Packed⟩

theorem ok0 : BLUCols.cols.map (dotCheck BLUCols.denom a0) = SolveR000.r0.raw := by decide +kernel

noncomputable def a1Raw : List Nat := [11, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a1Len : a1Raw.length = 232 := by decide +kernel
theorem a1Small : a1Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a1Packed : packNat radix (if false then a1Raw.reverse else a1Raw) = 0x1000000000c := by decide +kernel
noncomputable def a1 : Vec 232 false := ⟨a1Raw, 0x1000000000c, a1Len, a1Small, a1Packed⟩

theorem ok1 : BLUCols.cols.map (dotCheck BLUCols.denom a1) = SolveR000.r1.raw := by decide +kernel

noncomputable def a2Raw : List Nat := [39, 1337, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a2Len : a2Raw.length = 232 := by decide +kernel
theorem a2Small : a2Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a2Packed : packNat radix (if false then a2Raw.reverse else a2Raw) = 0x1000000053b0000000561 := by decide +kernel
noncomputable def a2 : Vec 232 false := ⟨a2Raw, 0x1000000053b0000000561, a2Len, a2Small, a2Packed⟩

theorem ok2 : BLUCols.cols.map (dotCheck BLUCols.denom a2) = SolveR000.r2.raw := by decide +kernel

noncomputable def a3Raw : List Nat := [927, 1300, 333, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a3Len : a3Raw.length = 232 := by decide +kernel
theorem a3Small : a3Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a3Packed : packNat radix (if false then a3Raw.reverse else a3Raw) = 0x1000000015000000007b10000000a01 := by decide +kernel
noncomputable def a3 : Vec 232 false := ⟨a3Raw, 0x1000000015000000007b10000000a01, a3Len, a3Small, a3Packed⟩

theorem ok3 : BLUCols.cols.map (dotCheck BLUCols.denom a3) = SolveR000.r3.raw := by decide +kernel

noncomputable def a4Raw : List Nat := [688, 1271, 708, 947, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a4Len : a4Raw.length = 232 := by decide +kernel
theorem a4Small : a4Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a4Packed : packNat radix (if false then a4Raw.reverse else a4Raw) = 0x100000003b70000000de3000000159c0000000e1f := by decide +kernel
noncomputable def a4 : Vec 232 false := ⟨a4Raw, 0x100000003b70000000de3000000159c0000000e1f, a4Len, a4Small, a4Packed⟩

theorem ok4 : BLUCols.cols.map (dotCheck BLUCols.denom a4) = SolveR000.r4.raw := by decide +kernel

noncomputable def a5Raw : List Nat := [164, 747, 1159, 757, 325, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a5Len : a5Raw.length = 232 := by decide +kernel
theorem a5Small : a5Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a5Packed : packNat radix (if false then a5Raw.reverse else a5Raw) = 0x1000000014a0000000813000000150e00000019f10000000c51 := by decide +kernel
noncomputable def a5 : Vec 232 false := ⟨a5Raw, 0x1000000014a0000000813000000150e00000019f10000000c51, a5Len, a5Small, a5Packed⟩

theorem ok5 : BLUCols.cols.map (dotCheck BLUCols.denom a5) = SolveR000.r5.raw := by decide +kernel

noncomputable def a6Raw : List Nat := [583, 690, 922, 1148, 823, 1321, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a6Len : a6Raw.length = 232 := by decide +kernel
theorem a6Small : a6Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a6Packed : packNat radix (if false then a6Raw.reverse else a6Raw) = 0x1000000052f0000001d13000000450600000058010000003e090000001570 := by decide +kernel
noncomputable def a6 : Vec 232 false := ⟨a6Raw, 0x1000000052f0000001d13000000450600000058010000003e090000001570, a6Len, a6Small, a6Packed⟩

theorem ok6 : BLUCols.cols.map (dotCheck BLUCols.denom a6) = SolveR000.r6.raw := by decide +kernel

noncomputable def a7Raw : List Nat := [175, 621, 1408, 60, 413, 540, 1251, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a7Len : a7Raw.length = 232 := by decide +kernel
theorem a7Small : a7Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a7Packed : packNat radix (if false then a7Raw.reverse else a7Raw) = 0x100000004ea0000001f8300000055990000007da70000006e5c0000003c7a0000001175 := by decide +kernel
noncomputable def a7 : Vec 232 false := ⟨a7Raw, 0x100000004ea0000001f8300000055990000007da70000006e5c0000003c7a0000001175, a7Len, a7Small, a7Packed⟩

theorem ok7 : BLUCols.cols.map (dotCheck BLUCols.denom a7) = SolveR000.r7.raw := by decide +kernel

noncomputable def a8Raw : List Nat := [115, 1246, 817, 973, 267, 17, 794, 451, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a8Len : a8Raw.length = 232 := by decide +kernel
theorem a8Small : a8Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a8Packed : packNat radix (if false then a8Raw.reverse else a8Raw) = 0x100000001cb0000000f8b00000037e40000006dd5000000848c00000069250000003a210000001249 := by decide +kernel
noncomputable def a8 : Vec 232 false := ⟨a8Raw, 0x100000001cb0000000f8b00000037e40000006dd5000000848c00000069250000003a210000001249, a8Len, a8Small, a8Packed⟩

theorem ok8 : BLUCols.cols.map (dotCheck BLUCols.denom a8) = SolveR000.r8.raw := by decide +kernel

noncomputable def a9Raw : List Nat := [102, 225, 314, 490, 76, 930, 1187, 104, 1391, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a9Len : a9Raw.length = 232 := by decide +kernel
theorem a9Small : a9Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a9Packed : packNat radix (if false then a9Raw.reverse else a9Raw) = 0x100000005780000002c040000009ff300000158c2000001e313000001c2fe0000011371000000669800000012d4 := by decide +kernel
noncomputable def a9 : Vec 232 false := ⟨a9Raw, 0x100000005780000002c040000009ff300000158c2000001e313000001c2fe0000011371000000669800000012d4, a9Len, a9Small, a9Packed⟩

theorem ok9 : BLUCols.cols.map (dotCheck BLUCols.denom a9) = SolveR000.r9.raw := by decide +kernel

noncomputable def a10Raw : List Nat := [1062, 793, 808, 418, 1237, 166, 532, 632, 532, 472, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a10Len : a10Raw.length = 232 := by decide +kernel
theorem a10Small : a10Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a10Packed : packNat radix (if false then a10Raw.reverse else a10Raw) = 0x100000001e200000012d900000055f0000000e93e0000019ea2000001f841000001ab22000000fb4900000063e300000019fd := by decide +kernel
noncomputable def a10 : Vec 232 false := ⟨a10Raw, 0x100000001e200000012d900000055f0000000e93e0000019ea2000001f841000001ab22000000fb4900000063e300000019fd, a10Len, a10Small, a10Packed⟩

theorem ok10 : BLUCols.cols.map (dotCheck BLUCols.denom a10) = SolveR000.r10.raw := by decide +kernel

noncomputable def a11Raw : List Nat := [1209, 472, 172, 712, 59, 912, 1218, 852, 159, 205, 1241, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a11Len : a11Raw.length = 232 := by decide +kernel
theorem a11Small : a11Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a11Packed : packNat radix (if false then a11Raw.reverse else a11Raw) = 0x100000004e4000000317e000000e29e0000026c220000046c86000005b5180000055991000003a761000001c3dc0000008ece0000001c2c := by decide +kernel
noncomputable def a11 : Vec 232 false := ⟨a11Raw, 0x100000004e4000000317e000000e29e0000026c220000046c86000005b5180000055991000003a761000001c3dc0000008ece0000001c2c, a11Len, a11Small, a11Packed⟩

theorem ok11 : BLUCols.cols.map (dotCheck BLUCols.denom a11) = SolveR000.r11.raw := by decide +kernel

noncomputable def a12Raw : List Nat := [805, 1344, 952, 1019, 81, 465, 158, 682, 1047, 1250, 1141, 1418, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a12Len : a12Raw.length = 232 := by decide +kernel
theorem a12Small : a12Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a12Packed : packNat radix (if false then a12Raw.reverse else a12Raw) = 0x1000000059600000041a500000162f60000048c7b00000a10fe00000fca92000011ef0b00000ec339000008a9d500000380b2000000ef8a000000287b := by decide +kernel
noncomputable def a12 : Vec 232 false := ⟨a12Raw, 0x1000000059600000041a500000162f60000048c7b00000a10fe00000fca92000011ef0b00000ec339000008a9d500000380b2000000ef8a000000287b, a12Len, a12Small, a12Packed⟩

theorem ok12 : BLUCols.cols.map (dotCheck BLUCols.denom a12) = SolveR000.r12.raw := by decide +kernel

noncomputable def a13Raw : List Nat := [1220, 1076, 480, 1045, 1037, 1158, 886, 63, 388, 172, 951, 947, 960, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a13Len : a13Raw.length = 232 := by decide +kernel
theorem a13Small : a13Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a13Packed : packNat radix (if false then a13Raw.reverse else a13Raw) = 0x100000003cd000000310100000125060000042d1200000a566100001247c9000017b0eb000016bc3200001029d900000876ef00000339cc000000de920000002890 := by decide +kernel
noncomputable def a13 : Vec 232 false := ⟨a13Raw, 0x100000003cd000000310100000125060000042d1200000a566100001247c9000017b0eb000016bc3200001029d900000876ef00000339cc000000de920000002890, a13Len, a13Small, a13Packed⟩

theorem ok13 : BLUCols.cols.map (dotCheck BLUCols.denom a13) = SolveR000.r13.raw := by decide +kernel

noncomputable def a14Raw : List Nat := [499, 959, 1134, 917, 423, 1136, 493, 553, 1419, 305, 969, 1129, 186, 282, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a14Len : a14Raw.length = 232 := by decide +kernel
theorem a14Small : a14Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a14Packed : packNat radix (if false then a14Raw.reverse else a14Raw) = 0x100000001280000000f670000006479000001a335000004d4e200000a8f5d0000117e170000162e0f0000158a3300000fe3de000008bd6100000378ee000000f35900000028a5 := by decide +kernel
noncomputable def a14 : Vec 232 false := ⟨a14Raw, 0x100000001280000000f670000006479000001a335000004d4e200000a8f5d0000117e170000162e0f0000158a3300000fe3de000008bd6100000378ee000000f35900000028a5, a14Len, a14Small, a14Packed⟩

theorem ok14 : BLUCols.cols.map (dotCheck BLUCols.denom a14) = SolveR000.r14.raw := by decide +kernel

noncomputable def a15Raw : List Nat := [1283, 1198, 861, 149, 52, 535, 1113, 636, 1270, 309, 1270, 600, 2, 814, 835, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a15Len : a15Raw.length = 232 := by decide +kernel
theorem a15Small : a15Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a15Packed : packNat radix (if false then a15Raw.reverse else a15Raw) = 0x10000000352000000314100000153f0000005a30d000010795c0000232c6e000038cdfd000046d84300004500b3000034ab5a00001f591000000e4996000004c8e100000118fc0000002ab0 := by decide +kernel
noncomputable def a15 : Vec 232 false := ⟨a15Raw, 0x10000000352000000314100000153f0000005a30d000010795c0000232c6e000038cdfd000046d84300004500b3000034ab5a00001f591000000e4996000004c8e100000118fc0000002ab0, a15Len, a15Small, a15Packed⟩

theorem ok15 : BLUCols.cols.map (dotCheck BLUCols.denom a15) = SolveR000.r15.raw := by decide +kernel

noncomputable def a16Raw : List Nat := [148, 752, 1312, 479, 344, 498, 465, 1369, 998, 184, 1382, 813, 715, 555, 558, 82, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a16Len : a16Raw.length = 232 := by decide +kernel
theorem a16Small : a16Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a16Packed : packNat radix (if false then a16Raw.reverse else a16Raw) = 0x10000000062000000077400000044810000017e2e000005ad7d00000fb3c1000020d58200003527150000437d150000438aa6000035268a000020897000000f2487000005245200000131e4000000299f := by decide +kernel
noncomputable def a16 : Vec 232 false := ⟨a16Raw, 0x10000000062000000077400000044810000017e2e000005ad7d00000fb3c1000020d58200003527150000437d150000438aa6000035268a000020897000000f2487000005245200000131e4000000299f, a16Len, a16Small, a16Packed⟩

theorem ok16 : BLUCols.cols.map (dotCheck BLUCols.denom a16) = SolveR000.r16.raw := by decide +kernel

noncomputable def a17Raw : List Nat := [354, 992, 1365, 938, 396, 32, 590, 402, 1155, 133, 1036, 902, 23, 795, 114, 240, 821, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a17Len : a17Raw.length = 232 := by decide +kernel
theorem a17Small : a17Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a17Packed : packNat radix (if false then a17Raw.reverse else a17Raw) = 0x1000000034600000034c800000192020000077903000018e08400003d814400007503d80000af2a0e0000d1316a0000c8e66600009b98a6000060f3e500003021fc000012a2a00000056bd300000122490000002831 := by decide +kernel
noncomputable def a17 : Vec 232 false := ⟨a17Raw, 0x1000000034600000034c800000192020000077903000018e08400003d814400007503d80000af2a0e0000d1316a0000c8e66600009b98a6000060f3e500003021fc000012a2a00000056bd300000122490000002831, a17Len, a17Small, a17Packed⟩

theorem ok17 : BLUCols.cols.map (dotCheck BLUCols.denom a17) = SolveR000.r17.raw := by decide +kernel

noncomputable def a18Raw : List Nat := [1226, 373, 708, 252, 1012, 255, 1385, 813, 1155, 138, 946, 91, 515, 738, 1255, 970, 1118, 1259, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a18Len : a18Raw.length = 232 := by decide +kernel
theorem a18Small : a18Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a18Packed : packNat radix (if false then a18Raw.reverse else a18Raw) = 0x100000004fd0000005892000002e9b200000f65f90000393d3a00009ed6d0000154e6d900024246b000031155f300035b49180002f630a900021944f500012ef26a000085e7a100002d5eb600000b61eb000001fbdf0000003782 := by decide +kernel
noncomputable def a18 : Vec 232 false := ⟨a18Raw, 0x100000004fd0000005892000002e9b200000f65f90000393d3a00009ed6d0000154e6d900024246b000031155f300035b49180002f630a900021944f500012ef26a000085e7a100002d5eb600000b61eb000001fbdf0000003782, a18Len, a18Small, a18Packed⟩

theorem ok18 : BLUCols.cols.map (dotCheck BLUCols.denom a18) = SolveR000.r18.raw := by decide +kernel

noncomputable def a19Raw : List Nat := [268, 988, 744, 1236, 1, 916, 758, 832, 843, 1253, 958, 496, 848, 326, 165, 1226, 88, 933, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a19Len : a19Raw.length = 232 := by decide +kernel
theorem a19Small : a19Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a19Packed : packNat radix (if false then a19Raw.reverse else a19Raw) = 0x10000000015000000047400000043480000020f7600000a6557000025508e000064b1630000d32ec800015f70eb0001d5ff7f0001fcb2e50001bed56600013e3d470000b6ed680000540f9c00001e556b0000084f74000001a08b0000003252 := by decide +kernel
noncomputable def a19 : Vec 232 false := ⟨a19Raw, 0x10000000015000000047400000043480000020f7600000a6557000025508e000064b1630000d32ec800015f70eb0001d5ff7f0001fcb2e50001bed56600013e3d470000b6ed680000540f9c00001e556b0000084f74000001a08b0000003252, a19Len, a19Small, a19Packed⟩

theorem ok19 : BLUCols.cols.map (dotCheck BLUCols.denom a19) = SolveR000.r19.raw := by decide +kernel

noncomputable def a20Raw : List Nat := [1304, 549, 1345, 1428, 40, 558, 1118, 739, 1401, 716, 1362, 1146, 932, 714, 80, 1407, 946, 983, 1048, 1396, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a20Len : a20Raw.length = 232 := by decide +kernel
theorem a20Small : a20Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a20Packed : packNat radix (if false then a20Raw.reverse else a20Raw) = 0x100000005880000006c72000003f6770000176e52000062243700013578810002fa34b50005dd3bfd000960ee59000c4b983d000d4796e1000bd4e3e00008ad665c000535a27a0002893ee40000fc994d00004cc97000001192fb000002d7420000004b0d := by decide +kernel
noncomputable def a20 : Vec 232 false := ⟨a20Raw, 0x100000005880000006c72000003f6770000176e52000062243700013578810002fa34b50005dd3bfd000960ee59000c4b983d000d4796e1000bd4e3e00008ad665c000535a27a0002893ee40000fc994d00004cc97000001192fb000002d7420000004b0d, a20Len, a20Small, a20Packed⟩

theorem ok20 : BLUCols.cols.map (dotCheck BLUCols.denom a20) = SolveR000.r20.raw := by decide +kernel

noncomputable def a21Raw : List Nat := [736, 831, 791, 904, 582, 1378, 249, 57, 1106, 19, 1408, 460, 478, 253, 416, 1140, 658, 435, 797, 417, 504, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a21Len : a21Raw.length = 232 := by decide +kernel
theorem a21Small : a21Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a21Packed : packNat radix (if false then a21Raw.reverse else a21Raw) = 0x1000000020d00000029d30000019d5200000a2c0900002db84800009bba380001a10adc000383714b000633856100090d7610000afff236000b2833140009713e160006a4aee10003db9b940001d40c730000b203b200003504b800000bef73000001eead0000003534 := by decide +kernel
noncomputable def a21 : Vec 232 false := ⟨a21Raw, 0x1000000020d00000029d30000019d5200000a2c0900002db84800009bba380001a10adc000383714b000633856100090d7610000afff236000b2833140009713e160006a4aee10003db9b940001d40c730000b203b200003504b800000bef73000001eead0000003534, a21Len, a21Small, a21Packed⟩

theorem ok21 : BLUCols.cols.map (dotCheck BLUCols.denom a21) = SolveR000.r21.raw := by decide +kernel

noncomputable def a22Raw : List Nat := [407, 191, 122, 1261, 253, 1409, 557, 265, 455, 787, 189, 433, 1157, 1157, 1425, 337, 913, 142, 728, 456, 1403, 768, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a22Len : a22Raw.length = 232 := by decide +kernel
theorem a22Small : a22Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a22Packed : packNat radix (if false then a22Raw.reverse else a22Raw) = 0x100000003160000004562000002eb68000013e88d00006055f000015fd1730003eef9d100090b74ca0010fd9320001a5f47a800221377740024d09346002150ddf600193d6fa6000ff5732600085ebd4100039aa306000140c14e000057adc800001214260000029f0200000039e0 := by decide +kernel
noncomputable def a22 : Vec 232 false := ⟨a22Raw, 0x100000003160000004562000002eb68000013e88d00006055f000015fd1730003eef9d100090b74ca0010fd9320001a5f47a800221377740024d09346002150ddf600193d6fa6000ff5732600085ebd4100039aa306000140c14e000057adc800001214260000029f0200000039e0, a22Len, a22Small, a22Packed⟩

theorem ok22 : BLUCols.cols.map (dotCheck BLUCols.denom a22) = SolveR000.r22.raw := by decide +kernel

noncomputable def a23Raw : List Nat := [1101, 1008, 997, 858, 27, 108, 1403, 522, 58, 373, 1019, 1021, 937, 226, 981, 1126, 1254, 1040, 439, 494, 1349, 1139, 478, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a23Len : a23Raw.length = 232 := by decide +kernel
theorem a23Small : a23Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem a23Packed : packNat radix (if false then a23Raw.reverse else a23Raw) = 0x100000001f50000002e8400000218f100000f6fb70000510af800014285960003f1f4560009f6c6300014a50ad5002382304e00331ceb1a003de580ad003f3b0dc300368386bc0027969c4500181b27b7000c364aaf000515b58e0001b5514d000073378e000016be99000003200e0000004627 := by decide +kernel
noncomputable def a23 : Vec 232 false := ⟨a23Raw, 0x100000001f50000002e8400000218f100000f6fb70000510af800014285960003f1f4560009f6c6300014a50ad5002382304e00331ceb1a003de580ad003f3b0dc300368386bc0027969c4500181b27b7000c364aaf000515b58e0001b5514d000073378e000016be99000003200e0000004627, a23Len, a23Small, a23Packed⟩

theorem ok23 : BLUCols.cols.map (dotCheck BLUCols.denom a23) = SolveR000.r23.raw := by decide +kernel

noncomputable def rows : List (RowCheck 232 BLUCols.cols BLUCols.denom) := [⟨a0, SolveR000.r0.raw, ok0⟩, ⟨a1, SolveR000.r1.raw, ok1⟩, ⟨a2, SolveR000.r2.raw, ok2⟩, ⟨a3, SolveR000.r3.raw, ok3⟩, ⟨a4, SolveR000.r4.raw, ok4⟩, ⟨a5, SolveR000.r5.raw, ok5⟩, ⟨a6, SolveR000.r6.raw, ok6⟩, ⟨a7, SolveR000.r7.raw, ok7⟩, ⟨a8, SolveR000.r8.raw, ok8⟩, ⟨a9, SolveR000.r9.raw, ok9⟩, ⟨a10, SolveR000.r10.raw, ok10⟩, ⟨a11, SolveR000.r11.raw, ok11⟩, ⟨a12, SolveR000.r12.raw, ok12⟩, ⟨a13, SolveR000.r13.raw, ok13⟩, ⟨a14, SolveR000.r14.raw, ok14⟩, ⟨a15, SolveR000.r15.raw, ok15⟩, ⟨a16, SolveR000.r16.raw, ok16⟩, ⟨a17, SolveR000.r17.raw, ok17⟩, ⟨a18, SolveR000.r18.raw, ok18⟩, ⟨a19, SolveR000.r19.raw, ok19⟩, ⟨a20, SolveR000.r20.raw, ok20⟩, ⟨a21, SolveR000.r21.raw, ok21⟩, ⟨a22, SolveR000.r22.raw, ok22⟩, ⟨a23, SolveR000.r23.raw, ok23⟩]

end CatalanCore.GNV.Witness.SeedPlus.BLUR000
