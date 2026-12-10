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

namespace CatalanCore.GNV.Witness.SeedPlus.MTR120

theorem ok120 : TCols.cols.map (dotCheck TCols.denom VSR120.m120) = TR120.t120.raw.drop 1 ++ [356] := by decide +kernel

theorem ok121 : TCols.cols.map (dotCheck TCols.denom VSR120.m121) = TR120.t121.raw.drop 1 ++ [1036] := by decide +kernel

theorem ok122 : TCols.cols.map (dotCheck TCols.denom VSR120.m122) = TR120.t122.raw.drop 1 ++ [1093] := by decide +kernel

theorem ok123 : TCols.cols.map (dotCheck TCols.denom VSR120.m123) = TR120.t123.raw.drop 1 ++ [208] := by decide +kernel

theorem ok124 : TCols.cols.map (dotCheck TCols.denom VSR120.m124) = TR120.t124.raw.drop 1 ++ [1071] := by decide +kernel

theorem ok125 : TCols.cols.map (dotCheck TCols.denom VSR120.m125) = TR120.t125.raw.drop 1 ++ [507] := by decide +kernel

theorem ok126 : TCols.cols.map (dotCheck TCols.denom VSR120.m126) = TR120.t126.raw.drop 1 ++ [99] := by decide +kernel

theorem ok127 : TCols.cols.map (dotCheck TCols.denom VSR120.m127) = TR120.t127.raw.drop 1 ++ [358] := by decide +kernel

theorem ok128 : TCols.cols.map (dotCheck TCols.denom VSR120.m128) = TR120.t128.raw.drop 1 ++ [485] := by decide +kernel

theorem ok129 : TCols.cols.map (dotCheck TCols.denom VSR120.m129) = TR120.t129.raw.drop 1 ++ [1037] := by decide +kernel

theorem ok130 : TCols.cols.map (dotCheck TCols.denom VSR120.m130) = TR120.t130.raw.drop 1 ++ [1386] := by decide +kernel

theorem ok131 : TCols.cols.map (dotCheck TCols.denom VSR120.m131) = TR120.t131.raw.drop 1 ++ [651] := by decide +kernel

theorem ok132 : TCols.cols.map (dotCheck TCols.denom VSR120.m132) = TR120.t132.raw.drop 1 ++ [1360] := by decide +kernel

theorem ok133 : TCols.cols.map (dotCheck TCols.denom VSR120.m133) = TR120.t133.raw.drop 1 ++ [124] := by decide +kernel

theorem ok134 : TCols.cols.map (dotCheck TCols.denom VSR120.m134) = TR120.t134.raw.drop 1 ++ [593] := by decide +kernel

theorem ok135 : TCols.cols.map (dotCheck TCols.denom VSR120.m135) = TR120.t135.raw.drop 1 ++ [1366] := by decide +kernel

theorem ok136 : TCols.cols.map (dotCheck TCols.denom VSR120.m136) = TR120.t136.raw.drop 1 ++ [1074] := by decide +kernel

theorem ok137 : TCols.cols.map (dotCheck TCols.denom VSR120.m137) = TR120.t137.raw.drop 1 ++ [46] := by decide +kernel

theorem ok138 : TCols.cols.map (dotCheck TCols.denom VSR120.m138) = TR120.t138.raw.drop 1 ++ [883] := by decide +kernel

theorem ok139 : TCols.cols.map (dotCheck TCols.denom VSR120.m139) = TR120.t139.raw.drop 1 ++ [572] := by decide +kernel

theorem ok140 : TCols.cols.map (dotCheck TCols.denom VSR120.m140) = TR120.t140.raw.drop 1 ++ [777] := by decide +kernel

theorem ok141 : TCols.cols.map (dotCheck TCols.denom VSR120.m141) = TR120.t141.raw.drop 1 ++ [483] := by decide +kernel

theorem ok142 : TCols.cols.map (dotCheck TCols.denom VSR120.m142) = TR120.t142.raw.drop 1 ++ [323] := by decide +kernel

theorem ok143 : TCols.cols.map (dotCheck TCols.denom VSR120.m143) = TR120.t143.raw.drop 1 ++ [1014] := by decide +kernel

noncomputable def rows : List (RowCheck 211 TCols.cols TCols.denom) := [⟨VSR120.m120, TR120.t120.raw.drop 1 ++ [356], ok120⟩, ⟨VSR120.m121, TR120.t121.raw.drop 1 ++ [1036], ok121⟩, ⟨VSR120.m122, TR120.t122.raw.drop 1 ++ [1093], ok122⟩, ⟨VSR120.m123, TR120.t123.raw.drop 1 ++ [208], ok123⟩, ⟨VSR120.m124, TR120.t124.raw.drop 1 ++ [1071], ok124⟩, ⟨VSR120.m125, TR120.t125.raw.drop 1 ++ [507], ok125⟩, ⟨VSR120.m126, TR120.t126.raw.drop 1 ++ [99], ok126⟩, ⟨VSR120.m127, TR120.t127.raw.drop 1 ++ [358], ok127⟩, ⟨VSR120.m128, TR120.t128.raw.drop 1 ++ [485], ok128⟩, ⟨VSR120.m129, TR120.t129.raw.drop 1 ++ [1037], ok129⟩, ⟨VSR120.m130, TR120.t130.raw.drop 1 ++ [1386], ok130⟩, ⟨VSR120.m131, TR120.t131.raw.drop 1 ++ [651], ok131⟩, ⟨VSR120.m132, TR120.t132.raw.drop 1 ++ [1360], ok132⟩, ⟨VSR120.m133, TR120.t133.raw.drop 1 ++ [124], ok133⟩, ⟨VSR120.m134, TR120.t134.raw.drop 1 ++ [593], ok134⟩, ⟨VSR120.m135, TR120.t135.raw.drop 1 ++ [1366], ok135⟩, ⟨VSR120.m136, TR120.t136.raw.drop 1 ++ [1074], ok136⟩, ⟨VSR120.m137, TR120.t137.raw.drop 1 ++ [46], ok137⟩, ⟨VSR120.m138, TR120.t138.raw.drop 1 ++ [883], ok138⟩, ⟨VSR120.m139, TR120.t139.raw.drop 1 ++ [572], ok139⟩, ⟨VSR120.m140, TR120.t140.raw.drop 1 ++ [777], ok140⟩, ⟨VSR120.m141, TR120.t141.raw.drop 1 ++ [483], ok141⟩, ⟨VSR120.m142, TR120.t142.raw.drop 1 ++ [323], ok142⟩, ⟨VSR120.m143, TR120.t143.raw.drop 1 ++ [1014], ok143⟩]

end CatalanCore.GNV.Witness.SeedPlus.MTR120
