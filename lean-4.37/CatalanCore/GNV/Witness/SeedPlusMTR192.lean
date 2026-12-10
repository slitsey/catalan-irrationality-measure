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

namespace CatalanCore.GNV.Witness.SeedPlus.MTR192

theorem ok192 : TCols.cols.map (dotCheck TCols.denom VSR192.m192) = TR192.t192.raw.drop 1 ++ [1039] := by decide +kernel

theorem ok193 : TCols.cols.map (dotCheck TCols.denom VSR192.m193) = TR192.t193.raw.drop 1 ++ [831] := by decide +kernel

theorem ok194 : TCols.cols.map (dotCheck TCols.denom VSR192.m194) = TR192.t194.raw.drop 1 ++ [1344] := by decide +kernel

theorem ok195 : TCols.cols.map (dotCheck TCols.denom VSR192.m195) = TR192.t195.raw.drop 1 ++ [327] := by decide +kernel

theorem ok196 : TCols.cols.map (dotCheck TCols.denom VSR192.m196) = TR192.t196.raw.drop 1 ++ [1167] := by decide +kernel

theorem ok197 : TCols.cols.map (dotCheck TCols.denom VSR192.m197) = TR192.t197.raw.drop 1 ++ [1089] := by decide +kernel

theorem ok198 : TCols.cols.map (dotCheck TCols.denom VSR192.m198) = TR192.t198.raw.drop 1 ++ [1221] := by decide +kernel

theorem ok199 : TCols.cols.map (dotCheck TCols.denom VSR192.m199) = TR192.t199.raw.drop 1 ++ [258] := by decide +kernel

theorem ok200 : TCols.cols.map (dotCheck TCols.denom VSR192.m200) = TR192.t200.raw.drop 1 ++ [527] := by decide +kernel

theorem ok201 : TCols.cols.map (dotCheck TCols.denom VSR192.m201) = TR192.t201.raw.drop 1 ++ [1427] := by decide +kernel

theorem ok202 : TCols.cols.map (dotCheck TCols.denom VSR192.m202) = TR192.t202.raw.drop 1 ++ [811] := by decide +kernel

theorem ok203 : TCols.cols.map (dotCheck TCols.denom VSR192.m203) = TR192.t203.raw.drop 1 ++ [233] := by decide +kernel

theorem ok204 : TCols.cols.map (dotCheck TCols.denom VSR192.m204) = TR192.t204.raw.drop 1 ++ [508] := by decide +kernel

theorem ok205 : TCols.cols.map (dotCheck TCols.denom VSR192.m205) = TR192.t205.raw.drop 1 ++ [122] := by decide +kernel

theorem ok206 : TCols.cols.map (dotCheck TCols.denom VSR192.m206) = TR192.t206.raw.drop 1 ++ [352] := by decide +kernel

theorem ok207 : TCols.cols.map (dotCheck TCols.denom VSR192.m207) = TR192.t207.raw.drop 1 ++ [842] := by decide +kernel

theorem ok208 : TCols.cols.map (dotCheck TCols.denom VSR192.m208) = TR192.t208.raw.drop 1 ++ [1383] := by decide +kernel

theorem ok209 : TCols.cols.map (dotCheck TCols.denom VSR192.m209) = TR192.t209.raw.drop 1 ++ [763] := by decide +kernel

theorem ok210 : TCols.cols.map (dotCheck TCols.denom VSR192.m210) = TR192.t210.raw.drop 1 ++ [487] := by decide +kernel

noncomputable def rows : List (RowCheck 211 TCols.cols TCols.denom) := [⟨VSR192.m192, TR192.t192.raw.drop 1 ++ [1039], ok192⟩, ⟨VSR192.m193, TR192.t193.raw.drop 1 ++ [831], ok193⟩, ⟨VSR192.m194, TR192.t194.raw.drop 1 ++ [1344], ok194⟩, ⟨VSR192.m195, TR192.t195.raw.drop 1 ++ [327], ok195⟩, ⟨VSR192.m196, TR192.t196.raw.drop 1 ++ [1167], ok196⟩, ⟨VSR192.m197, TR192.t197.raw.drop 1 ++ [1089], ok197⟩, ⟨VSR192.m198, TR192.t198.raw.drop 1 ++ [1221], ok198⟩, ⟨VSR192.m199, TR192.t199.raw.drop 1 ++ [258], ok199⟩, ⟨VSR192.m200, TR192.t200.raw.drop 1 ++ [527], ok200⟩, ⟨VSR192.m201, TR192.t201.raw.drop 1 ++ [1427], ok201⟩, ⟨VSR192.m202, TR192.t202.raw.drop 1 ++ [811], ok202⟩, ⟨VSR192.m203, TR192.t203.raw.drop 1 ++ [233], ok203⟩, ⟨VSR192.m204, TR192.t204.raw.drop 1 ++ [508], ok204⟩, ⟨VSR192.m205, TR192.t205.raw.drop 1 ++ [122], ok205⟩, ⟨VSR192.m206, TR192.t206.raw.drop 1 ++ [352], ok206⟩, ⟨VSR192.m207, TR192.t207.raw.drop 1 ++ [842], ok207⟩, ⟨VSR192.m208, TR192.t208.raw.drop 1 ++ [1383], ok208⟩, ⟨VSR192.m209, TR192.t209.raw.drop 1 ++ [763], ok209⟩, ⟨VSR192.m210, TR192.t210.raw.drop 1 ++ [487], ok210⟩]

end CatalanCore.GNV.Witness.SeedPlus.MTR192
