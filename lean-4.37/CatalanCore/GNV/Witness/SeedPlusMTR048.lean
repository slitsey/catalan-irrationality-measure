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

namespace CatalanCore.GNV.Witness.SeedPlus.MTR048

theorem ok48 : TCols.cols.map (dotCheck TCols.denom VSR048.m48) = TR048.t48.raw.drop 1 ++ [723] := by decide +kernel

theorem ok49 : TCols.cols.map (dotCheck TCols.denom VSR048.m49) = TR048.t49.raw.drop 1 ++ [668] := by decide +kernel

theorem ok50 : TCols.cols.map (dotCheck TCols.denom VSR048.m50) = TR048.t50.raw.drop 1 ++ [1311] := by decide +kernel

theorem ok51 : TCols.cols.map (dotCheck TCols.denom VSR048.m51) = TR048.t51.raw.drop 1 ++ [327] := by decide +kernel

theorem ok52 : TCols.cols.map (dotCheck TCols.denom VSR048.m52) = TR048.t52.raw.drop 1 ++ [1160] := by decide +kernel

theorem ok53 : TCols.cols.map (dotCheck TCols.denom VSR048.m53) = TR048.t53.raw.drop 1 ++ [409] := by decide +kernel

theorem ok54 : TCols.cols.map (dotCheck TCols.denom VSR048.m54) = TR048.t54.raw.drop 1 ++ [540] := by decide +kernel

theorem ok55 : TCols.cols.map (dotCheck TCols.denom VSR048.m55) = TR048.t55.raw.drop 1 ++ [872] := by decide +kernel

theorem ok56 : TCols.cols.map (dotCheck TCols.denom VSR048.m56) = TR048.t56.raw.drop 1 ++ [1304] := by decide +kernel

theorem ok57 : TCols.cols.map (dotCheck TCols.denom VSR048.m57) = TR048.t57.raw.drop 1 ++ [243] := by decide +kernel

theorem ok58 : TCols.cols.map (dotCheck TCols.denom VSR048.m58) = TR048.t58.raw.drop 1 ++ [1076] := by decide +kernel

theorem ok59 : TCols.cols.map (dotCheck TCols.denom VSR048.m59) = TR048.t59.raw.drop 1 ++ [916] := by decide +kernel

theorem ok60 : TCols.cols.map (dotCheck TCols.denom VSR048.m60) = TR048.t60.raw.drop 1 ++ [280] := by decide +kernel

theorem ok61 : TCols.cols.map (dotCheck TCols.denom VSR048.m61) = TR048.t61.raw.drop 1 ++ [400] := by decide +kernel

theorem ok62 : TCols.cols.map (dotCheck TCols.denom VSR048.m62) = TR048.t62.raw.drop 1 ++ [70] := by decide +kernel

theorem ok63 : TCols.cols.map (dotCheck TCols.denom VSR048.m63) = TR048.t63.raw.drop 1 ++ [1333] := by decide +kernel

theorem ok64 : TCols.cols.map (dotCheck TCols.denom VSR048.m64) = TR048.t64.raw.drop 1 ++ [749] := by decide +kernel

theorem ok65 : TCols.cols.map (dotCheck TCols.denom VSR048.m65) = TR048.t65.raw.drop 1 ++ [322] := by decide +kernel

theorem ok66 : TCols.cols.map (dotCheck TCols.denom VSR048.m66) = TR048.t66.raw.drop 1 ++ [1104] := by decide +kernel

theorem ok67 : TCols.cols.map (dotCheck TCols.denom VSR048.m67) = TR048.t67.raw.drop 1 ++ [542] := by decide +kernel

theorem ok68 : TCols.cols.map (dotCheck TCols.denom VSR048.m68) = TR048.t68.raw.drop 1 ++ [698] := by decide +kernel

theorem ok69 : TCols.cols.map (dotCheck TCols.denom VSR048.m69) = TR048.t69.raw.drop 1 ++ [1241] := by decide +kernel

theorem ok70 : TCols.cols.map (dotCheck TCols.denom VSR048.m70) = TR048.t70.raw.drop 1 ++ [879] := by decide +kernel

theorem ok71 : TCols.cols.map (dotCheck TCols.denom VSR048.m71) = TR048.t71.raw.drop 1 ++ [1075] := by decide +kernel

noncomputable def rows : List (RowCheck 211 TCols.cols TCols.denom) := [⟨VSR048.m48, TR048.t48.raw.drop 1 ++ [723], ok48⟩, ⟨VSR048.m49, TR048.t49.raw.drop 1 ++ [668], ok49⟩, ⟨VSR048.m50, TR048.t50.raw.drop 1 ++ [1311], ok50⟩, ⟨VSR048.m51, TR048.t51.raw.drop 1 ++ [327], ok51⟩, ⟨VSR048.m52, TR048.t52.raw.drop 1 ++ [1160], ok52⟩, ⟨VSR048.m53, TR048.t53.raw.drop 1 ++ [409], ok53⟩, ⟨VSR048.m54, TR048.t54.raw.drop 1 ++ [540], ok54⟩, ⟨VSR048.m55, TR048.t55.raw.drop 1 ++ [872], ok55⟩, ⟨VSR048.m56, TR048.t56.raw.drop 1 ++ [1304], ok56⟩, ⟨VSR048.m57, TR048.t57.raw.drop 1 ++ [243], ok57⟩, ⟨VSR048.m58, TR048.t58.raw.drop 1 ++ [1076], ok58⟩, ⟨VSR048.m59, TR048.t59.raw.drop 1 ++ [916], ok59⟩, ⟨VSR048.m60, TR048.t60.raw.drop 1 ++ [280], ok60⟩, ⟨VSR048.m61, TR048.t61.raw.drop 1 ++ [400], ok61⟩, ⟨VSR048.m62, TR048.t62.raw.drop 1 ++ [70], ok62⟩, ⟨VSR048.m63, TR048.t63.raw.drop 1 ++ [1333], ok63⟩, ⟨VSR048.m64, TR048.t64.raw.drop 1 ++ [749], ok64⟩, ⟨VSR048.m65, TR048.t65.raw.drop 1 ++ [322], ok65⟩, ⟨VSR048.m66, TR048.t66.raw.drop 1 ++ [1104], ok66⟩, ⟨VSR048.m67, TR048.t67.raw.drop 1 ++ [542], ok67⟩, ⟨VSR048.m68, TR048.t68.raw.drop 1 ++ [698], ok68⟩, ⟨VSR048.m69, TR048.t69.raw.drop 1 ++ [1241], ok69⟩, ⟨VSR048.m70, TR048.t70.raw.drop 1 ++ [879], ok70⟩, ⟨VSR048.m71, TR048.t71.raw.drop 1 ++ [1075], ok71⟩]

end CatalanCore.GNV.Witness.SeedPlus.MTR048
