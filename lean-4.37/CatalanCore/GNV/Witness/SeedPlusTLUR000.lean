module

public import CatalanCore.GNV.Witness.SeedPlusBridge
public import CatalanCore.GNV.Witness.SeedPlusTLUCols
public import CatalanCore.GNV.Witness.SeedPlusTR000
public import CatalanCore.GNV.Witness.SeedPlusTR024
public import CatalanCore.GNV.Witness.SeedPlusTR048
public import CatalanCore.GNV.Witness.SeedPlusTR072
public import CatalanCore.GNV.Witness.SeedPlusTR096
public import CatalanCore.GNV.Witness.SeedPlusTR120
public import CatalanCore.GNV.Witness.SeedPlusTR144
public import CatalanCore.GNV.Witness.SeedPlusTR168
public import CatalanCore.GNV.Witness.SeedPlusTR192

@[expose] public section

open CatalanCore.GNV.Witness.SeedMinus CatalanCore.GNV.Witness.SeedPlus
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option profiler true
set_option profiler.threshold 1

namespace CatalanCore.GNV.Witness.SeedPlus.TLUR000

noncomputable def a0Raw : List Nat := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a0Len : a0Raw.length = 211 := by decide +kernel
theorem a0Small : a0Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a0Packed : packNat radix (if false then a0Raw.reverse else a0Raw) = 0x1 := by decide +kernel
noncomputable def a0 : Vec 211 false := ⟨a0Raw, 0x1, a0Len, a0Small, a0Packed⟩

theorem ok0 : TLUCols.cols.map (dotCheck TLUCols.denom a0) = TR000.t0.raw := by decide +kernel

noncomputable def a1Raw : List Nat := [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a1Len : a1Raw.length = 211 := by decide +kernel
theorem a1Small : a1Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a1Packed : packNat radix (if false then a1Raw.reverse else a1Raw) = 0x10000000001 := by decide +kernel
noncomputable def a1 : Vec 211 false := ⟨a1Raw, 0x10000000001, a1Len, a1Small, a1Packed⟩

theorem ok1 : TLUCols.cols.map (dotCheck TLUCols.denom a1) = TR000.t1.raw := by decide +kernel

noncomputable def a2Raw : List Nat := [0, 1219, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a2Len : a2Raw.length = 211 := by decide +kernel
theorem a2Small : a2Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a2Packed : packNat radix (if false then a2Raw.reverse else a2Raw) = 0x100000004c500000004c4 := by decide +kernel
noncomputable def a2 : Vec 211 false := ⟨a2Raw, 0x100000004c500000004c4, a2Len, a2Small, a2Packed⟩

theorem ok2 : TLUCols.cols.map (dotCheck TLUCols.denom a2) = TR000.t2.raw := by decide +kernel

noncomputable def a3Raw : List Nat := [0, 1039, 262, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a3Len : a3Raw.length = 211 := by decide +kernel
theorem a3Small : a3Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a3Packed : packNat radix (if false then a3Raw.reverse else a3Raw) = 0x10000000109000000061e0000000516 := by decide +kernel
noncomputable def a3 : Vec 211 false := ⟨a3Raw, 0x10000000109000000061e0000000516, a3Len, a3Small, a3Packed⟩

theorem ok3 : TLUCols.cols.map (dotCheck TLUCols.denom a3) = TR000.t3.raw := by decide +kernel

noncomputable def a4Raw : List Nat := [0, 61, 610, 631, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a4Len : a4Raw.length = 211 := by decide +kernel
theorem a4Small : a4Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a4Packed : packNat radix (if false then a4Raw.reverse else a4Raw) = 0x1000000027b00000009cd0000000c6a0000000517 := by decide +kernel
noncomputable def a4 : Vec 211 false := ⟨a4Raw, 0x1000000027b00000009cd0000000c6a0000000517, a4Len, a4Small, a4Packed⟩

theorem ok4 : TLUCols.cols.map (dotCheck TLUCols.denom a4) = TR000.t4.raw := by decide +kernel

noncomputable def a5Raw : List Nat := [0, 961, 1422, 315, 809, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a5Len : a5Raw.length = 211 := by decide +kernel
theorem a5Small : a5Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a5Packed : packNat radix (if false then a5Raw.reverse else a5Raw) = 0x1000000032e0000000de90000001c3f0000001f370000000db4 := by decide +kernel
noncomputable def a5 : Vec 211 false := ⟨a5Raw, 0x1000000032e0000000de90000001c3f0000001f370000000db4, a5Len, a5Small, a5Packed⟩

theorem ok5 : TLUCols.cols.map (dotCheck TLUCols.denom a5) = TR000.t5.raw := by decide +kernel

noncomputable def a6Raw : List Nat := [0, 1061, 934, 1131, 457, 1291, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a6Len : a6Raw.length = 211 := by decide +kernel
theorem a6Small : a6Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a6Packed : packNat radix (if false then a6Raw.reverse else a6Raw) = 0x100000005110000001b0f0000003e110000004e1a0000003913000000130b := by decide +kernel
noncomputable def a6 : Vec 211 false := ⟨a6Raw, 0x100000005110000001b0f0000003e110000004e1a0000003913000000130b, a6Len, a6Small, a6Packed⟩

theorem ok6 : TLUCols.cols.map (dotCheck TLUCols.denom a6) = TR000.t6.raw := by decide +kernel

noncomputable def a7Raw : List Nat := [0, 1422, 64, 1240, 1404, 253, 1135, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a7Len : a7Raw.length = 211 := by decide +kernel
theorem a7Small : a7Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a7Packed : packNat radix (if false then a7Raw.reverse else a7Raw) = 0x100000004760000001bac0000004d110000007d790000007c280000004a18000000158f := by decide +kernel
noncomputable def a7 : Vec 211 false := ⟨a7Raw, 0x100000004760000001bac0000004d110000007d790000007c280000004a18000000158f, a7Len, a7Small, a7Packed⟩

theorem ok7 : TLUCols.cols.map (dotCheck TLUCols.denom a7) = TR000.t7.raw := by decide +kernel

noncomputable def a8Raw : List Nat := [0, 1398, 743, 465, 120, 531, 554, 425, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a8Len : a8Raw.length = 211 := by decide +kernel
theorem a8Small : a8Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a8Packed : packNat radix (if false then a8Raw.reverse else a8Raw) = 0x100000001b10000000de5000000322400000065ae0000007e0a00000063570000003599000000108d := by decide +kernel
noncomputable def a8 : Vec 211 false := ⟨a8Raw, 0x100000001b10000000de5000000322400000065ae0000007e0a00000063570000003599000000108d, a8Len, a8Small, a8Packed⟩

theorem ok8 : TLUCols.cols.map (dotCheck TLUCols.denom a8) = TR000.t8.raw := by decide +kernel

noncomputable def a9Raw : List Nat := [0, 335, 1029, 944, 861, 1191, 325, 1026, 772, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a9Len : a9Raw.length = 211 := by decide +kernel
theorem a9Small : a9Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a9Packed : packNat radix (if false then a9Raw.reverse else a9Raw) = 0x1000000030d0000001c46000000721700000109cd0000018d870000018e880000010d9200000074f50000001954 := by decide +kernel
noncomputable def a9 : Vec 211 false := ⟨a9Raw, 0x1000000030d0000001c46000000721700000109cd0000018d870000018e880000010d9200000074f50000001954, a9Len, a9Small, a9Packed⟩

theorem ok9 : TLUCols.cols.map (dotCheck TLUCols.denom a9) = TR000.t9.raw := by decide +kernel

noncomputable def a10Raw : List Nat := [0, 372, 107, 1099, 635, 653, 401, 613, 1244, 26, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a10Len : a10Raw.length = 211 := by decide +kernel
theorem a10Small : a10Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a10Packed : packNat radix (if false then a10Raw.reverse else a10Raw) = 0x1000000002400000005f30000002d65000000a3be0000015c24000001dc50000001b3fc0000010b5d00000067d5000000141f := by decide +kernel
noncomputable def a10 : Vec 211 false := ⟨a10Raw, 0x1000000002400000005f30000002d65000000a3be0000015c24000001dc50000001b3fc0000010b5d00000067d5000000141f, a10Len, a10Small, a10Packed⟩

theorem ok10 : TLUCols.cols.map (dotCheck TLUCols.denom a10) = TR000.t10.raw := by decide +kernel

noncomputable def a11Raw : List Nat := [0, 1094, 1223, 626, 711, 139, 937, 533, 1171, 492, 867, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a11Len : a11Raw.length = 211 := by decide +kernel
theorem a11Small : a11Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a11Packed : packNat radix (if false then a11Raw.reverse else a11Raw) = 0x1000000036e0000002401000000aeeb000002038f000003fcc40000058bcc000005801e000003ddb4000001e2b70000009f530000001e72 := by decide +kernel
noncomputable def a11 : Vec 211 false := ⟨a11Raw, 0x1000000036e0000002401000000aeeb000002038f000003fcc40000058bcc000005801e000003ddb4000001e2b70000009f530000001e72, a11Len, a11Small, a11Packed⟩

theorem ok11 : TLUCols.cols.map (dotCheck TLUCols.denom a11) = TR000.t11.raw := by decide +kernel

noncomputable def a12Raw : List Nat := [0, 941, 1283, 977, 1332, 340, 159, 860, 741, 359, 351, 782, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a12Len : a12Raw.length = 211 := by decide +kernel
theorem a12Small : a12Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a12Packed : packNat radix (if false then a12Raw.reverse else a12Raw) = 0x1000000031a000000233b000000b7fb000002472c000004e4ac00000785c90000087e4400000717f60000045d37000001f652000000a2fb0000001fbe := by decide +kernel
noncomputable def a12 : Vec 211 false := ⟨a12Raw, 0x1000000031a000000233b000000b7fb000002472c000004e4ac00000785c90000087e4400000717f60000045d37000001f652000000a2fb0000001fbe, a12Len, a12Small, a12Packed⟩

theorem ok12 : TLUCols.cols.map (dotCheck TLUCols.denom a12) = TR000.t12.raw := by decide +kernel

noncomputable def a13Raw : List Nat := [0, 1329, 646, 1248, 946, 1200, 546, 442, 207, 350, 164, 537, 528, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a13Len : a13Raw.length = 211 := by decide +kernel
theorem a13Small : a13Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a13Packed : packNat radix (if false then a13Raw.reverse else a13Raw) = 0x1000000021d0000001b27000000a0f500000243b00000058605000009a2b800000c5fce00000be05f00000896e9000004b799000001faef000000a1050000001fd0 := by decide +kernel
noncomputable def a13 : Vec 211 false := ⟨a13Raw, 0x1000000021d0000001b27000000a0f500000243b00000058605000009a2b800000c5fce00000be05f00000896e9000004b799000001faef000000a1050000001fd0, a13Len, a13Small, a13Packed⟩

theorem ok13 : TLUCols.cols.map (dotCheck TLUCols.denom a13) = TR000.t13.raw := by decide +kernel

noncomputable def a14Raw : List Nat := [0, 998, 361, 935, 1326, 1066, 1236, 172, 366, 1181, 438, 718, 1251, 782, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a14Len : a14Raw.length = 211 := by decide +kernel
theorem a14Small : a14Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a14Packed : packNat radix (if false then a14Raw.reverse else a14Raw) = 0x1000000031c0000002cf40000012d22000004d0a300000d72fb00001b20c1000028c29400002e550b00002804fc00001a271200000cc7e5000004921f00000124360000002a4f := by decide +kernel
noncomputable def a14 : Vec 211 false := ⟨a14Raw, 0x1000000031c0000002cf40000012d22000004d0a300000d72fb00001b20c1000028c29400002e550b00002804fc00001a271200000cc7e5000004921f00000124360000002a4f, a14Len, a14Small, a14Packed⟩

theorem ok14 : TLUCols.cols.map (dotCheck TLUCols.denom a14) = TR000.t14.raw := by decide +kernel

noncomputable def a15Raw : List Nat := [0, 738, 1246, 185, 76, 1386, 801, 81, 733, 1271, 1138, 158, 1242, 947, 1281, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a15Len : a15Raw.length = 211 := by decide +kernel
theorem a15Small : a15Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a15Packed : packNat radix (if false then a15Raw.reverse else a15Raw) = 0x100000005100000004a2a000001fe130000087e210000190a0e000036090500005823b500006ea7e800006bce3400005176fd00002f4d45000014aae300000689ef00000167490000002c14 := by decide +kernel
noncomputable def a15 : Vec 211 false := ⟨a15Raw, 0x100000005100000004a2a000001fe130000087e210000190a0e000036090500005823b500006ea7e800006bce3400005176fd00002f4d45000014aae300000689ef00000167490000002c14, a15Len, a15Small, a15Packed⟩

theorem ok15 : TLUCols.cols.map (dotCheck TLUCols.denom a15) = TR000.t15.raw := by decide +kernel

noncomputable def a16Raw : List Nat := [0, 69, 896, 118, 360, 1186, 1078, 1028, 787, 406, 523, 875, 853, 1111, 278, 1180, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a16Len : a16Raw.length = 211 := by decide +kernel
theorem a16Small : a16Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a16Packed : packNat radix (if false then a16Raw.reverse else a16Raw) = 0x100000004ac00000046b2000001f9b7000008d6f200001bae0d0000404d0200007296b200009fb0a70000afb1e2000098ebfc000068d58d0000380288000016e4a7000006ebee000001708500000029fd := by decide +kernel
noncomputable def a16 : Vec 211 false := ⟨a16Raw, 0x100000004ac00000046b2000001f9b7000008d6f200001bae0d0000404d0200007296b200009fb0a70000afb1e2000098ebfc000068d58d0000380288000016e4a7000006ebee000001708500000029fd, a16Len, a16Small, a16Packed⟩

theorem ok16 : TLUCols.cols.map (dotCheck TLUCols.denom a16) = TR000.t16.raw := by decide +kernel

noncomputable def a17Raw : List Nat := [0, 365, 549, 1100, 189, 542, 979, 1216, 144, 1151, 1327, 900, 1366, 37, 1029, 1262, 1086, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a17Len : a17Raw.length = 211 := by decide +kernel
theorem a17Small : a17Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a17Packed : packNat radix (if false then a17Raw.reverse else a17Raw) = 0x1000000044f00000049560000024daf00000b8ef500002878f4000068e12c0000d0402c000143b8b600018f16c6000188c78a000134ed360000c13e6100005efcd0000023de14000009fe6a000001e7e200000033bb := by decide +kernel
noncomputable def a17 : Vec 211 false := ⟨a17Raw, 0x1000000044f00000049560000024daf00000b8ef500002878f4000068e12c0000d0402c000143b8b600018f16c6000188c78a000134ed360000c13e6100005efcd0000023de14000009fe6a000001e7e200000033bb, a17Len, a17Small, a17Packed⟩

theorem ok17 : TLUCols.cols.map (dotCheck TLUCols.denom a17) = TR000.t17.raw := by decide +kernel

noncomputable def a18Raw : List Nat := [0, 209, 458, 1050, 118, 576, 365, 1306, 928, 1030, 436, 410, 388, 729, 239, 45, 728, 679, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a18Len : a18Raw.length = 211 := by decide +kernel
theorem a18Small : a18Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a18Packed : packNat radix (if false then a18Raw.reverse else a18Raw) = 0x100000002b900000030880000019995000008705e00001f24ec00005568510000b470e500012c7aa40001901c640001ad9b1b00017555a10001068f3d000094eee8000043a7760000184413000006ab140000014f7e00000025df := by decide +kernel
noncomputable def a18 : Vec 211 false := ⟨a18Raw, 0x100000002b900000030880000019995000008705e00001f24ec00005568510000b470e500012c7aa40001901c640001ad9b1b00017555a10001068f3d000094eee8000043a7760000184413000006ab140000014f7e00000025df, a18Len, a18Small, a18Packed⟩

theorem ok18 : TLUCols.cols.map (dotCheck TLUCols.denom a18) = TR000.t18.raw := by decide +kernel

noncomputable def a19Raw : List Nat := [0, 172, 823, 758, 607, 1381, 335, 761, 597, 10, 1352, 836, 1127, 1361, 355, 870, 743, 409, 869, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a19Len : a19Raw.length = 211 := by decide +kernel
theorem a19Small : a19Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a19Packed : packNat radix (if false then a19Raw.reverse else a19Raw) = 0x100000003780000003f5e000002293600000bec3200002e8fbd000088b7a1000138ff7700023bd33e00034e51cd00040058650003fafb22000341dea300022f6951000130e6df000084d25b00002d089000000b682600000203f30000003437 := by decide +kernel
noncomputable def a19 : Vec 211 false := ⟨a19Raw, 0x100000003780000003f5e000002293600000bec3200002e8fbd000088b7a1000138ff7700023bd33e00034e51cd00040058650003fafb22000341dea300022f6951000130e6df000084d25b00002d089000000b682600000203f30000003437, a19Len, a19Small, a19Packed⟩

theorem ok19 : TLUCols.cols.map (dotCheck TLUCols.denom a19) = TR000.t19.raw := by decide +kernel

noncomputable def a20Raw : List Nat := [0, 869, 1286, 1148, 1090, 577, 331, 777, 876, 1041, 934, 207, 1090, 370, 1020, 327, 1315, 142, 917, 802, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a20Len : a20Raw.length = 211 := by decide +kernel
theorem a20Small : a20Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a20Packed : packNat radix (if false then a20Raw.reverse else a20Raw) = 0x100000003360000003fd90000025d3200000e213d00003bb52f0000bdad810001d63d310003a4011b0005dc5f6a0007bdb8ba00086fbae3000799b6fd0005a69d08000372e3970001b624f30000ae2eb700003636ff00000cc3590000022a120000003b10 := by decide +kernel
noncomputable def a20 : Vec 211 false := ⟨a20Raw, 0x100000003360000003fd90000025d3200000e213d00003bb52f0000bdad810001d63d310003a4011b0005dc5f6a0007bdb8ba00086fbae3000799b6fd0005a69d08000372e3970001b624f30000ae2eb700003636ff00000cc3590000022a120000003b10, a20Len, a20Small, a20Packed⟩

theorem ok20 : TLUCols.cols.map (dotCheck TLUCols.denom a20) = TR000.t20.raw := by decide +kernel

noncomputable def a21Raw : List Nat := [0, 976, 1150, 172, 167, 886, 645, 146, 85, 1305, 314, 198, 694, 923, 564, 951, 702, 843, 1091, 721, 878, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a21Len : a21Raw.length = 211 := by decide +kernel
theorem a21Small : a21Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a21Packed : packNat radix (if false then a21Raw.reverse else a21Raw) = 0x10000000383000000483b000002ca9c0000118ed500004ea83000010ab33b0002c62d250005f10ecc000a663184000f07098d00120a415300120a1d95000f04c6ba000a5eef3f0005e52cbe0002b99737000101537f0000499e2600000f9f0e0000024bde0000003464 := by decide +kernel
noncomputable def a21 : Vec 211 false := ⟨a21Raw, 0x10000000383000000483b000002ca9c0000118ed500004ea83000010ab33b0002c62d250005f10ecc000a663184000f07098d00120a415300120a1d95000f04c6ba000a5eef3f0005e52cbe0002b99737000101537f0000499e2600000f9f0e0000024bde0000003464, a21Len, a21Small, a21Packed⟩

theorem ok21 : TLUCols.cols.map (dotCheck TLUCols.denom a21) = TR000.t21.raw := by decide +kernel

noncomputable def a22Raw : List Nat := [0, 1171, 27, 135, 1228, 214, 55, 781, 868, 346, 528, 1068, 433, 1287, 1140, 384, 374, 1416, 962, 1167, 736, 1351, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a22Len : a22Raw.length = 211 := by decide +kernel
theorem a22Small : a22Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a22Packed : packNat radix (if false then a22Raw.reverse else a22Raw) = 0x1000000055d000000729a000004985100001e041000008be9f60001eee9370005636294000c20b36200166973cd0022622ee0002c197598002f765198002ae6f2df002082f5e000148f22d5000ac34a8f00049b9d830001957f7c00006cd131000015c7e600000300c00000003d38 := by decide +kernel
noncomputable def a22 : Vec 211 false := ⟨a22Raw, 0x1000000055d000000729a000004985100001e041000008be9f60001eee9370005636294000c20b36200166973cd0022622ee0002c197598002f765198002ae6f2df002082f5e000148f22d5000ac34a8f00049b9d830001957f7c00006cd131000015c7e600000300c00000003d38, a22Len, a22Small, a22Packed⟩

theorem ok22 : TLUCols.cols.map (dotCheck TLUCols.denom a22) = TR000.t22.raw := by decide +kernel

noncomputable def a23Raw : List Nat := [0, 329, 547, 1073, 1329, 432, 233, 888, 1155, 193, 1091, 1187, 606, 237, 861, 868, 1152, 770, 717, 738, 607, 1335, 831, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem a23Len : a23Raw.length = 211 := by decide +kernel
theorem a23Small : a23Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem a23Packed : packNat radix (if false then a23Raw.reverse else a23Raw) = 0x100000003560000004d9e00000364a600001822ff00007a58710001d6113a00058e08d7000d91707e001b399471002d6a9ce3003f80df32004acef6df004a703d1d003e943add002c598824001a5e30f7000d0c05c200054f00890001bed070000073af4d000016af0500000328b9000000431c := by decide +kernel
noncomputable def a23 : Vec 211 false := ⟨a23Raw, 0x100000003560000004d9e00000364a600001822ff00007a58710001d6113a00058e08d7000d91707e001b399471002d6a9ce3003f80df32004acef6df004a703d1d003e943add002c598824001a5e30f7000d0c05c200054f00890001bed070000073af4d000016af0500000328b9000000431c, a23Len, a23Small, a23Packed⟩

theorem ok23 : TLUCols.cols.map (dotCheck TLUCols.denom a23) = TR000.t23.raw := by decide +kernel

noncomputable def rows : List (RowCheck 211 TLUCols.cols TLUCols.denom) := [⟨a0, TR000.t0.raw, ok0⟩, ⟨a1, TR000.t1.raw, ok1⟩, ⟨a2, TR000.t2.raw, ok2⟩, ⟨a3, TR000.t3.raw, ok3⟩, ⟨a4, TR000.t4.raw, ok4⟩, ⟨a5, TR000.t5.raw, ok5⟩, ⟨a6, TR000.t6.raw, ok6⟩, ⟨a7, TR000.t7.raw, ok7⟩, ⟨a8, TR000.t8.raw, ok8⟩, ⟨a9, TR000.t9.raw, ok9⟩, ⟨a10, TR000.t10.raw, ok10⟩, ⟨a11, TR000.t11.raw, ok11⟩, ⟨a12, TR000.t12.raw, ok12⟩, ⟨a13, TR000.t13.raw, ok13⟩, ⟨a14, TR000.t14.raw, ok14⟩, ⟨a15, TR000.t15.raw, ok15⟩, ⟨a16, TR000.t16.raw, ok16⟩, ⟨a17, TR000.t17.raw, ok17⟩, ⟨a18, TR000.t18.raw, ok18⟩, ⟨a19, TR000.t19.raw, ok19⟩, ⟨a20, TR000.t20.raw, ok20⟩, ⟨a21, TR000.t21.raw, ok21⟩, ⟨a22, TR000.t22.raw, ok22⟩, ⟨a23, TR000.t23.raw, ok23⟩]

end CatalanCore.GNV.Witness.SeedPlus.TLUR000
