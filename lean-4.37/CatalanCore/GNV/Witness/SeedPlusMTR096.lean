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

namespace CatalanCore.GNV.Witness.SeedPlus.MTR096

theorem ok96 : TCols.cols.map (dotCheck TCols.denom VSR096.m96) = TR096.t96.raw.drop 1 ++ [47] := by decide +kernel

theorem ok97 : TCols.cols.map (dotCheck TCols.denom VSR096.m97) = TR096.t97.raw.drop 1 ++ [68] := by decide +kernel

theorem ok98 : TCols.cols.map (dotCheck TCols.denom VSR096.m98) = TR096.t98.raw.drop 1 ++ [177] := by decide +kernel

theorem ok99 : TCols.cols.map (dotCheck TCols.denom VSR096.m99) = TR096.t99.raw.drop 1 ++ [1235] := by decide +kernel

theorem ok100 : TCols.cols.map (dotCheck TCols.denom VSR096.m100) = TR096.t100.raw.drop 1 ++ [806] := by decide +kernel

theorem ok101 : TCols.cols.map (dotCheck TCols.denom VSR096.m101) = TR096.t101.raw.drop 1 ++ [1022] := by decide +kernel

theorem ok102 : TCols.cols.map (dotCheck TCols.denom VSR096.m102) = TR096.t102.raw.drop 1 ++ [1083] := by decide +kernel

theorem ok103 : TCols.cols.map (dotCheck TCols.denom VSR096.m103) = TR096.t103.raw.drop 1 ++ [78] := by decide +kernel

theorem ok104 : TCols.cols.map (dotCheck TCols.denom VSR096.m104) = TR096.t104.raw.drop 1 ++ [724] := by decide +kernel

theorem ok105 : TCols.cols.map (dotCheck TCols.denom VSR096.m105) = TR096.t105.raw.drop 1 ++ [150] := by decide +kernel

theorem ok106 : TCols.cols.map (dotCheck TCols.denom VSR096.m106) = TR096.t106.raw.drop 1 ++ [772] := by decide +kernel

theorem ok107 : TCols.cols.map (dotCheck TCols.denom VSR096.m107) = TR096.t107.raw.drop 1 ++ [966] := by decide +kernel

theorem ok108 : TCols.cols.map (dotCheck TCols.denom VSR096.m108) = TR096.t108.raw.drop 1 ++ [465] := by decide +kernel

theorem ok109 : TCols.cols.map (dotCheck TCols.denom VSR096.m109) = TR096.t109.raw.drop 1 ++ [78] := by decide +kernel

theorem ok110 : TCols.cols.map (dotCheck TCols.denom VSR096.m110) = TR096.t110.raw.drop 1 ++ [1094] := by decide +kernel

theorem ok111 : TCols.cols.map (dotCheck TCols.denom VSR096.m111) = TR096.t111.raw.drop 1 ++ [502] := by decide +kernel

theorem ok112 : TCols.cols.map (dotCheck TCols.denom VSR096.m112) = TR096.t112.raw.drop 1 ++ [318] := by decide +kernel

theorem ok113 : TCols.cols.map (dotCheck TCols.denom VSR096.m113) = TR096.t113.raw.drop 1 ++ [834] := by decide +kernel

theorem ok114 : TCols.cols.map (dotCheck TCols.denom VSR096.m114) = TR096.t114.raw.drop 1 ++ [732] := by decide +kernel

theorem ok115 : TCols.cols.map (dotCheck TCols.denom VSR096.m115) = TR096.t115.raw.drop 1 ++ [533] := by decide +kernel

theorem ok116 : TCols.cols.map (dotCheck TCols.denom VSR096.m116) = TR096.t116.raw.drop 1 ++ [1206] := by decide +kernel

theorem ok117 : TCols.cols.map (dotCheck TCols.denom VSR096.m117) = TR096.t117.raw.drop 1 ++ [569] := by decide +kernel

theorem ok118 : TCols.cols.map (dotCheck TCols.denom VSR096.m118) = TR096.t118.raw.drop 1 ++ [725] := by decide +kernel

theorem ok119 : TCols.cols.map (dotCheck TCols.denom VSR096.m119) = TR096.t119.raw.drop 1 ++ [728] := by decide +kernel

noncomputable def rows : List (RowCheck 211 TCols.cols TCols.denom) := [⟨VSR096.m96, TR096.t96.raw.drop 1 ++ [47], ok96⟩, ⟨VSR096.m97, TR096.t97.raw.drop 1 ++ [68], ok97⟩, ⟨VSR096.m98, TR096.t98.raw.drop 1 ++ [177], ok98⟩, ⟨VSR096.m99, TR096.t99.raw.drop 1 ++ [1235], ok99⟩, ⟨VSR096.m100, TR096.t100.raw.drop 1 ++ [806], ok100⟩, ⟨VSR096.m101, TR096.t101.raw.drop 1 ++ [1022], ok101⟩, ⟨VSR096.m102, TR096.t102.raw.drop 1 ++ [1083], ok102⟩, ⟨VSR096.m103, TR096.t103.raw.drop 1 ++ [78], ok103⟩, ⟨VSR096.m104, TR096.t104.raw.drop 1 ++ [724], ok104⟩, ⟨VSR096.m105, TR096.t105.raw.drop 1 ++ [150], ok105⟩, ⟨VSR096.m106, TR096.t106.raw.drop 1 ++ [772], ok106⟩, ⟨VSR096.m107, TR096.t107.raw.drop 1 ++ [966], ok107⟩, ⟨VSR096.m108, TR096.t108.raw.drop 1 ++ [465], ok108⟩, ⟨VSR096.m109, TR096.t109.raw.drop 1 ++ [78], ok109⟩, ⟨VSR096.m110, TR096.t110.raw.drop 1 ++ [1094], ok110⟩, ⟨VSR096.m111, TR096.t111.raw.drop 1 ++ [502], ok111⟩, ⟨VSR096.m112, TR096.t112.raw.drop 1 ++ [318], ok112⟩, ⟨VSR096.m113, TR096.t113.raw.drop 1 ++ [834], ok113⟩, ⟨VSR096.m114, TR096.t114.raw.drop 1 ++ [732], ok114⟩, ⟨VSR096.m115, TR096.t115.raw.drop 1 ++ [533], ok115⟩, ⟨VSR096.m116, TR096.t116.raw.drop 1 ++ [1206], ok116⟩, ⟨VSR096.m117, TR096.t117.raw.drop 1 ++ [569], ok117⟩, ⟨VSR096.m118, TR096.t118.raw.drop 1 ++ [725], ok118⟩, ⟨VSR096.m119, TR096.t119.raw.drop 1 ++ [728], ok119⟩]

end CatalanCore.GNV.Witness.SeedPlus.MTR096
