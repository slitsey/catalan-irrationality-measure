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

namespace CatalanCore.GNV.Witness.SeedPlus.MTR024

theorem ok24 : TCols.cols.map (dotCheck TCols.denom VSR024.m24) = TR024.t24.raw.drop 1 ++ [1101] := by decide +kernel

theorem ok25 : TCols.cols.map (dotCheck TCols.denom VSR024.m25) = TR024.t25.raw.drop 1 ++ [462] := by decide +kernel

theorem ok26 : TCols.cols.map (dotCheck TCols.denom VSR024.m26) = TR024.t26.raw.drop 1 ++ [877] := by decide +kernel

theorem ok27 : TCols.cols.map (dotCheck TCols.denom VSR024.m27) = TR024.t27.raw.drop 1 ++ [976] := by decide +kernel

theorem ok28 : TCols.cols.map (dotCheck TCols.denom VSR024.m28) = TR024.t28.raw.drop 1 ++ [93] := by decide +kernel

theorem ok29 : TCols.cols.map (dotCheck TCols.denom VSR024.m29) = TR024.t29.raw.drop 1 ++ [411] := by decide +kernel

theorem ok30 : TCols.cols.map (dotCheck TCols.denom VSR024.m30) = TR024.t30.raw.drop 1 ++ [463] := by decide +kernel

theorem ok31 : TCols.cols.map (dotCheck TCols.denom VSR024.m31) = TR024.t31.raw.drop 1 ++ [1138] := by decide +kernel

theorem ok32 : TCols.cols.map (dotCheck TCols.denom VSR024.m32) = TR024.t32.raw.drop 1 ++ [340] := by decide +kernel

theorem ok33 : TCols.cols.map (dotCheck TCols.denom VSR024.m33) = TR024.t33.raw.drop 1 ++ [1095] := by decide +kernel

theorem ok34 : TCols.cols.map (dotCheck TCols.denom VSR024.m34) = TR024.t34.raw.drop 1 ++ [579] := by decide +kernel

theorem ok35 : TCols.cols.map (dotCheck TCols.denom VSR024.m35) = TR024.t35.raw.drop 1 ++ [441] := by decide +kernel

theorem ok36 : TCols.cols.map (dotCheck TCols.denom VSR024.m36) = TR024.t36.raw.drop 1 ++ [203] := by decide +kernel

theorem ok37 : TCols.cols.map (dotCheck TCols.denom VSR024.m37) = TR024.t37.raw.drop 1 ++ [517] := by decide +kernel

theorem ok38 : TCols.cols.map (dotCheck TCols.denom VSR024.m38) = TR024.t38.raw.drop 1 ++ [1264] := by decide +kernel

theorem ok39 : TCols.cols.map (dotCheck TCols.denom VSR024.m39) = TR024.t39.raw.drop 1 ++ [1351] := by decide +kernel

theorem ok40 : TCols.cols.map (dotCheck TCols.denom VSR024.m40) = TR024.t40.raw.drop 1 ++ [519] := by decide +kernel

theorem ok41 : TCols.cols.map (dotCheck TCols.denom VSR024.m41) = TR024.t41.raw.drop 1 ++ [784] := by decide +kernel

theorem ok42 : TCols.cols.map (dotCheck TCols.denom VSR024.m42) = TR024.t42.raw.drop 1 ++ [720] := by decide +kernel

theorem ok43 : TCols.cols.map (dotCheck TCols.denom VSR024.m43) = TR024.t43.raw.drop 1 ++ [1045] := by decide +kernel

theorem ok44 : TCols.cols.map (dotCheck TCols.denom VSR024.m44) = TR024.t44.raw.drop 1 ++ [499] := by decide +kernel

theorem ok45 : TCols.cols.map (dotCheck TCols.denom VSR024.m45) = TR024.t45.raw.drop 1 ++ [915] := by decide +kernel

theorem ok46 : TCols.cols.map (dotCheck TCols.denom VSR024.m46) = TR024.t46.raw.drop 1 ++ [256] := by decide +kernel

theorem ok47 : TCols.cols.map (dotCheck TCols.denom VSR024.m47) = TR024.t47.raw.drop 1 ++ [481] := by decide +kernel

noncomputable def rows : List (RowCheck 211 TCols.cols TCols.denom) := [⟨VSR024.m24, TR024.t24.raw.drop 1 ++ [1101], ok24⟩, ⟨VSR024.m25, TR024.t25.raw.drop 1 ++ [462], ok25⟩, ⟨VSR024.m26, TR024.t26.raw.drop 1 ++ [877], ok26⟩, ⟨VSR024.m27, TR024.t27.raw.drop 1 ++ [976], ok27⟩, ⟨VSR024.m28, TR024.t28.raw.drop 1 ++ [93], ok28⟩, ⟨VSR024.m29, TR024.t29.raw.drop 1 ++ [411], ok29⟩, ⟨VSR024.m30, TR024.t30.raw.drop 1 ++ [463], ok30⟩, ⟨VSR024.m31, TR024.t31.raw.drop 1 ++ [1138], ok31⟩, ⟨VSR024.m32, TR024.t32.raw.drop 1 ++ [340], ok32⟩, ⟨VSR024.m33, TR024.t33.raw.drop 1 ++ [1095], ok33⟩, ⟨VSR024.m34, TR024.t34.raw.drop 1 ++ [579], ok34⟩, ⟨VSR024.m35, TR024.t35.raw.drop 1 ++ [441], ok35⟩, ⟨VSR024.m36, TR024.t36.raw.drop 1 ++ [203], ok36⟩, ⟨VSR024.m37, TR024.t37.raw.drop 1 ++ [517], ok37⟩, ⟨VSR024.m38, TR024.t38.raw.drop 1 ++ [1264], ok38⟩, ⟨VSR024.m39, TR024.t39.raw.drop 1 ++ [1351], ok39⟩, ⟨VSR024.m40, TR024.t40.raw.drop 1 ++ [519], ok40⟩, ⟨VSR024.m41, TR024.t41.raw.drop 1 ++ [784], ok41⟩, ⟨VSR024.m42, TR024.t42.raw.drop 1 ++ [720], ok42⟩, ⟨VSR024.m43, TR024.t43.raw.drop 1 ++ [1045], ok43⟩, ⟨VSR024.m44, TR024.t44.raw.drop 1 ++ [499], ok44⟩, ⟨VSR024.m45, TR024.t45.raw.drop 1 ++ [915], ok45⟩, ⟨VSR024.m46, TR024.t46.raw.drop 1 ++ [256], ok46⟩, ⟨VSR024.m47, TR024.t47.raw.drop 1 ++ [481], ok47⟩]

end CatalanCore.GNV.Witness.SeedPlus.MTR024
