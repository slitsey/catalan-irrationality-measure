module

public import CatalanCore.GNV.Witness.SeedPlusBridge
public import CatalanCore.GNV.Witness.SeedPlusTCols
public import CatalanCore.GNV.Witness.SeedPlusVSR000
public import CatalanCore.GNV.Witness.SeedPlusVSR024
public import CatalanCore.GNV.Witness.SeedPlusVSR048
public import CatalanCore.GNV.Witness.SeedPlusVSR072
public import CatalanCore.GNV.Witness.SeedPlusVSR096
public import CatalanCore.GNV.Witness.SeedPlusVSR120
public import CatalanCore.GNV.Witness.SeedPlusVSR144
public import CatalanCore.GNV.Witness.SeedPlusVSR168
public import CatalanCore.GNV.Witness.SeedPlusVSR192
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

namespace CatalanCore.GNV.Witness.SeedPlus.MTR000

theorem ok0 : TCols.cols.map (dotCheck TCols.denom VSR000.m0) = TR000.t0.raw.drop 1 ++ [331] := by decide +kernel

theorem ok1 : TCols.cols.map (dotCheck TCols.denom VSR000.m1) = TR000.t1.raw.drop 1 ++ [971] := by decide +kernel

theorem ok2 : TCols.cols.map (dotCheck TCols.denom VSR000.m2) = TR000.t2.raw.drop 1 ++ [680] := by decide +kernel

theorem ok3 : TCols.cols.map (dotCheck TCols.denom VSR000.m3) = TR000.t3.raw.drop 1 ++ [9] := by decide +kernel

theorem ok4 : TCols.cols.map (dotCheck TCols.denom VSR000.m4) = TR000.t4.raw.drop 1 ++ [599] := by decide +kernel

theorem ok5 : TCols.cols.map (dotCheck TCols.denom VSR000.m5) = TR000.t5.raw.drop 1 ++ [1177] := by decide +kernel

theorem ok6 : TCols.cols.map (dotCheck TCols.denom VSR000.m6) = TR000.t6.raw.drop 1 ++ [1273] := by decide +kernel

theorem ok7 : TCols.cols.map (dotCheck TCols.denom VSR000.m7) = TR000.t7.raw.drop 1 ++ [289] := by decide +kernel

theorem ok8 : TCols.cols.map (dotCheck TCols.denom VSR000.m8) = TR000.t8.raw.drop 1 ++ [215] := by decide +kernel

theorem ok9 : TCols.cols.map (dotCheck TCols.denom VSR000.m9) = TR000.t9.raw.drop 1 ++ [581] := by decide +kernel

theorem ok10 : TCols.cols.map (dotCheck TCols.denom VSR000.m10) = TR000.t10.raw.drop 1 ++ [670] := by decide +kernel

theorem ok11 : TCols.cols.map (dotCheck TCols.denom VSR000.m11) = TR000.t11.raw.drop 1 ++ [1272] := by decide +kernel

theorem ok12 : TCols.cols.map (dotCheck TCols.denom VSR000.m12) = TR000.t12.raw.drop 1 ++ [1133] := by decide +kernel

theorem ok13 : TCols.cols.map (dotCheck TCols.denom VSR000.m13) = TR000.t13.raw.drop 1 ++ [322] := by decide +kernel

theorem ok14 : TCols.cols.map (dotCheck TCols.denom VSR000.m14) = TR000.t14.raw.drop 1 ++ [364] := by decide +kernel

theorem ok15 : TCols.cols.map (dotCheck TCols.denom VSR000.m15) = TR000.t15.raw.drop 1 ++ [91] := by decide +kernel

theorem ok16 : TCols.cols.map (dotCheck TCols.denom VSR000.m16) = TR000.t16.raw.drop 1 ++ [186] := by decide +kernel

theorem ok17 : TCols.cols.map (dotCheck TCols.denom VSR000.m17) = TR000.t17.raw.drop 1 ++ [791] := by decide +kernel

theorem ok18 : TCols.cols.map (dotCheck TCols.denom VSR000.m18) = TR000.t18.raw.drop 1 ++ [911] := by decide +kernel

theorem ok19 : TCols.cols.map (dotCheck TCols.denom VSR000.m19) = TR000.t19.raw.drop 1 ++ [1030] := by decide +kernel

theorem ok20 : TCols.cols.map (dotCheck TCols.denom VSR000.m20) = TR000.t20.raw.drop 1 ++ [605] := by decide +kernel

theorem ok21 : TCols.cols.map (dotCheck TCols.denom VSR000.m21) = TR000.t21.raw.drop 1 ++ [1040] := by decide +kernel

theorem ok22 : TCols.cols.map (dotCheck TCols.denom VSR000.m22) = TR000.t22.raw.drop 1 ++ [1341] := by decide +kernel

theorem ok23 : TCols.cols.map (dotCheck TCols.denom VSR000.m23) = TR000.t23.raw.drop 1 ++ [795] := by decide +kernel

noncomputable def rows : List (RowCheck 211 TCols.cols TCols.denom) := [⟨VSR000.m0, TR000.t0.raw.drop 1 ++ [331], ok0⟩, ⟨VSR000.m1, TR000.t1.raw.drop 1 ++ [971], ok1⟩, ⟨VSR000.m2, TR000.t2.raw.drop 1 ++ [680], ok2⟩, ⟨VSR000.m3, TR000.t3.raw.drop 1 ++ [9], ok3⟩, ⟨VSR000.m4, TR000.t4.raw.drop 1 ++ [599], ok4⟩, ⟨VSR000.m5, TR000.t5.raw.drop 1 ++ [1177], ok5⟩, ⟨VSR000.m6, TR000.t6.raw.drop 1 ++ [1273], ok6⟩, ⟨VSR000.m7, TR000.t7.raw.drop 1 ++ [289], ok7⟩, ⟨VSR000.m8, TR000.t8.raw.drop 1 ++ [215], ok8⟩, ⟨VSR000.m9, TR000.t9.raw.drop 1 ++ [581], ok9⟩, ⟨VSR000.m10, TR000.t10.raw.drop 1 ++ [670], ok10⟩, ⟨VSR000.m11, TR000.t11.raw.drop 1 ++ [1272], ok11⟩, ⟨VSR000.m12, TR000.t12.raw.drop 1 ++ [1133], ok12⟩, ⟨VSR000.m13, TR000.t13.raw.drop 1 ++ [322], ok13⟩, ⟨VSR000.m14, TR000.t14.raw.drop 1 ++ [364], ok14⟩, ⟨VSR000.m15, TR000.t15.raw.drop 1 ++ [91], ok15⟩, ⟨VSR000.m16, TR000.t16.raw.drop 1 ++ [186], ok16⟩, ⟨VSR000.m17, TR000.t17.raw.drop 1 ++ [791], ok17⟩, ⟨VSR000.m18, TR000.t18.raw.drop 1 ++ [911], ok18⟩, ⟨VSR000.m19, TR000.t19.raw.drop 1 ++ [1030], ok19⟩, ⟨VSR000.m20, TR000.t20.raw.drop 1 ++ [605], ok20⟩, ⟨VSR000.m21, TR000.t21.raw.drop 1 ++ [1040], ok21⟩, ⟨VSR000.m22, TR000.t22.raw.drop 1 ++ [1341], ok22⟩, ⟨VSR000.m23, TR000.t23.raw.drop 1 ++ [795], ok23⟩]

end CatalanCore.GNV.Witness.SeedPlus.MTR000
