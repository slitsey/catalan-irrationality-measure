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

namespace CatalanCore.GNV.Witness.SeedPlus.MTR168

theorem ok168 : TCols.cols.map (dotCheck TCols.denom VSR168.m168) = TR168.t168.raw.drop 1 ++ [613] := by decide +kernel

theorem ok169 : TCols.cols.map (dotCheck TCols.denom VSR168.m169) = TR168.t169.raw.drop 1 ++ [1194] := by decide +kernel

theorem ok170 : TCols.cols.map (dotCheck TCols.denom VSR168.m170) = TR168.t170.raw.drop 1 ++ [720] := by decide +kernel

theorem ok171 : TCols.cols.map (dotCheck TCols.denom VSR168.m171) = TR168.t171.raw.drop 1 ++ [559] := by decide +kernel

theorem ok172 : TCols.cols.map (dotCheck TCols.denom VSR168.m172) = TR168.t172.raw.drop 1 ++ [1404] := by decide +kernel

theorem ok173 : TCols.cols.map (dotCheck TCols.denom VSR168.m173) = TR168.t173.raw.drop 1 ++ [18] := by decide +kernel

theorem ok174 : TCols.cols.map (dotCheck TCols.denom VSR168.m174) = TR168.t174.raw.drop 1 ++ [1346] := by decide +kernel

theorem ok175 : TCols.cols.map (dotCheck TCols.denom VSR168.m175) = TR168.t175.raw.drop 1 ++ [163] := by decide +kernel

theorem ok176 : TCols.cols.map (dotCheck TCols.denom VSR168.m176) = TR168.t176.raw.drop 1 ++ [762] := by decide +kernel

theorem ok177 : TCols.cols.map (dotCheck TCols.denom VSR168.m177) = TR168.t177.raw.drop 1 ++ [1349] := by decide +kernel

theorem ok178 : TCols.cols.map (dotCheck TCols.denom VSR168.m178) = TR168.t178.raw.drop 1 ++ [39] := by decide +kernel

theorem ok179 : TCols.cols.map (dotCheck TCols.denom VSR168.m179) = TR168.t179.raw.drop 1 ++ [958] := by decide +kernel

theorem ok180 : TCols.cols.map (dotCheck TCols.denom VSR168.m180) = TR168.t180.raw.drop 1 ++ [44] := by decide +kernel

theorem ok181 : TCols.cols.map (dotCheck TCols.denom VSR168.m181) = TR168.t181.raw.drop 1 ++ [816] := by decide +kernel

theorem ok182 : TCols.cols.map (dotCheck TCols.denom VSR168.m182) = TR168.t182.raw.drop 1 ++ [470] := by decide +kernel

theorem ok183 : TCols.cols.map (dotCheck TCols.denom VSR168.m183) = TR168.t183.raw.drop 1 ++ [67] := by decide +kernel

theorem ok184 : TCols.cols.map (dotCheck TCols.denom VSR168.m184) = TR168.t184.raw.drop 1 ++ [1138] := by decide +kernel

theorem ok185 : TCols.cols.map (dotCheck TCols.denom VSR168.m185) = TR168.t185.raw.drop 1 ++ [1403] := by decide +kernel

theorem ok186 : TCols.cols.map (dotCheck TCols.denom VSR168.m186) = TR168.t186.raw.drop 1 ++ [669] := by decide +kernel

theorem ok187 : TCols.cols.map (dotCheck TCols.denom VSR168.m187) = TR168.t187.raw.drop 1 ++ [508] := by decide +kernel

theorem ok188 : TCols.cols.map (dotCheck TCols.denom VSR168.m188) = TR168.t188.raw.drop 1 ++ [230] := by decide +kernel

theorem ok189 : TCols.cols.map (dotCheck TCols.denom VSR168.m189) = TR168.t189.raw.drop 1 ++ [727] := by decide +kernel

theorem ok190 : TCols.cols.map (dotCheck TCols.denom VSR168.m190) = TR168.t190.raw.drop 1 ++ [836] := by decide +kernel

theorem ok191 : TCols.cols.map (dotCheck TCols.denom VSR168.m191) = TR168.t191.raw.drop 1 ++ [285] := by decide +kernel

noncomputable def rows : List (RowCheck 211 TCols.cols TCols.denom) := [⟨VSR168.m168, TR168.t168.raw.drop 1 ++ [613], ok168⟩, ⟨VSR168.m169, TR168.t169.raw.drop 1 ++ [1194], ok169⟩, ⟨VSR168.m170, TR168.t170.raw.drop 1 ++ [720], ok170⟩, ⟨VSR168.m171, TR168.t171.raw.drop 1 ++ [559], ok171⟩, ⟨VSR168.m172, TR168.t172.raw.drop 1 ++ [1404], ok172⟩, ⟨VSR168.m173, TR168.t173.raw.drop 1 ++ [18], ok173⟩, ⟨VSR168.m174, TR168.t174.raw.drop 1 ++ [1346], ok174⟩, ⟨VSR168.m175, TR168.t175.raw.drop 1 ++ [163], ok175⟩, ⟨VSR168.m176, TR168.t176.raw.drop 1 ++ [762], ok176⟩, ⟨VSR168.m177, TR168.t177.raw.drop 1 ++ [1349], ok177⟩, ⟨VSR168.m178, TR168.t178.raw.drop 1 ++ [39], ok178⟩, ⟨VSR168.m179, TR168.t179.raw.drop 1 ++ [958], ok179⟩, ⟨VSR168.m180, TR168.t180.raw.drop 1 ++ [44], ok180⟩, ⟨VSR168.m181, TR168.t181.raw.drop 1 ++ [816], ok181⟩, ⟨VSR168.m182, TR168.t182.raw.drop 1 ++ [470], ok182⟩, ⟨VSR168.m183, TR168.t183.raw.drop 1 ++ [67], ok183⟩, ⟨VSR168.m184, TR168.t184.raw.drop 1 ++ [1138], ok184⟩, ⟨VSR168.m185, TR168.t185.raw.drop 1 ++ [1403], ok185⟩, ⟨VSR168.m186, TR168.t186.raw.drop 1 ++ [669], ok186⟩, ⟨VSR168.m187, TR168.t187.raw.drop 1 ++ [508], ok187⟩, ⟨VSR168.m188, TR168.t188.raw.drop 1 ++ [230], ok188⟩, ⟨VSR168.m189, TR168.t189.raw.drop 1 ++ [727], ok189⟩, ⟨VSR168.m190, TR168.t190.raw.drop 1 ++ [836], ok190⟩, ⟨VSR168.m191, TR168.t191.raw.drop 1 ++ [285], ok191⟩]

end CatalanCore.GNV.Witness.SeedPlus.MTR168
