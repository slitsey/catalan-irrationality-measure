module

public import CatalanCore.GNV.Witness.SeedMinusLRows000
public import CatalanCore.GNV.Witness.SeedMinusLRows024
public import CatalanCore.GNV.Witness.SeedMinusRRows000
public import CatalanCore.GNV.Witness.SeedMinusSData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P2R000

theorem check0 : SData.cols.map (dotCheck (radix ^ 231) LRows000.r21) = RRows000.r0Raw := by
  decide +kernel

theorem check1 : SData.cols.map (dotCheck (radix ^ 231) LRows000.r22) = RRows000.r1Raw := by
  decide +kernel

theorem check2 : SData.cols.map (dotCheck (radix ^ 231) LRows000.r23) = RRows000.r2Raw := by
  decide +kernel

theorem check3 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r24) = RRows000.r3Raw := by
  decide +kernel

theorem check4 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r25) = RRows000.r4Raw := by
  decide +kernel

theorem check5 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r26) = RRows000.r5Raw := by
  decide +kernel

theorem check6 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r27) = RRows000.r6Raw := by
  decide +kernel

theorem check7 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r28) = RRows000.r7Raw := by
  decide +kernel

theorem check8 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r29) = RRows000.r8Raw := by
  decide +kernel

theorem check9 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r30) = RRows000.r9Raw := by
  decide +kernel

theorem check10 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r31) = RRows000.r10Raw := by
  decide +kernel

theorem check11 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r32) = RRows000.r11Raw := by
  decide +kernel

theorem check12 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r33) = RRows000.r12Raw := by
  decide +kernel

theorem check13 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r34) = RRows000.r13Raw := by
  decide +kernel

theorem check14 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r35) = RRows000.r14Raw := by
  decide +kernel

theorem check15 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r36) = RRows000.r15Raw := by
  decide +kernel

theorem check16 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r37) = RRows000.r16Raw := by
  decide +kernel

theorem check17 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r38) = RRows000.r17Raw := by
  decide +kernel

theorem check18 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r39) = RRows000.r18Raw := by
  decide +kernel

theorem check19 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r40) = RRows000.r19Raw := by
  decide +kernel

theorem check20 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r41) = RRows000.r20Raw := by
  decide +kernel

theorem check21 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r42) = RRows000.r21Raw := by
  decide +kernel

theorem check22 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r43) = RRows000.r22Raw := by
  decide +kernel

theorem check23 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r44) = RRows000.r23Raw := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P2R000
