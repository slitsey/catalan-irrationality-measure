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

namespace CatalanCore.GNV.Witness.SeedPlus.MTR072

theorem ok72 : TCols.cols.map (dotCheck TCols.denom VSR072.m72) = TR072.t72.raw.drop 1 ++ [1292] := by decide +kernel

theorem ok73 : TCols.cols.map (dotCheck TCols.denom VSR072.m73) = TR072.t73.raw.drop 1 ++ [1088] := by decide +kernel

theorem ok74 : TCols.cols.map (dotCheck TCols.denom VSR072.m74) = TR072.t74.raw.drop 1 ++ [696] := by decide +kernel

theorem ok75 : TCols.cols.map (dotCheck TCols.denom VSR072.m75) = TR072.t75.raw.drop 1 ++ [810] := by decide +kernel

theorem ok76 : TCols.cols.map (dotCheck TCols.denom VSR072.m76) = TR072.t76.raw.drop 1 ++ [47] := by decide +kernel

theorem ok77 : TCols.cols.map (dotCheck TCols.denom VSR072.m77) = TR072.t77.raw.drop 1 ++ [383] := by decide +kernel

theorem ok78 : TCols.cols.map (dotCheck TCols.denom VSR072.m78) = TR072.t78.raw.drop 1 ++ [1145] := by decide +kernel

theorem ok79 : TCols.cols.map (dotCheck TCols.denom VSR072.m79) = TR072.t79.raw.drop 1 ++ [710] := by decide +kernel

theorem ok80 : TCols.cols.map (dotCheck TCols.denom VSR072.m80) = TR072.t80.raw.drop 1 ++ [161] := by decide +kernel

theorem ok81 : TCols.cols.map (dotCheck TCols.denom VSR072.m81) = TR072.t81.raw.drop 1 ++ [579] := by decide +kernel

theorem ok82 : TCols.cols.map (dotCheck TCols.denom VSR072.m82) = TR072.t82.raw.drop 1 ++ [1136] := by decide +kernel

theorem ok83 : TCols.cols.map (dotCheck TCols.denom VSR072.m83) = TR072.t83.raw.drop 1 ++ [406] := by decide +kernel

theorem ok84 : TCols.cols.map (dotCheck TCols.denom VSR072.m84) = TR072.t84.raw.drop 1 ++ [621] := by decide +kernel

theorem ok85 : TCols.cols.map (dotCheck TCols.denom VSR072.m85) = TR072.t85.raw.drop 1 ++ [1318] := by decide +kernel

theorem ok86 : TCols.cols.map (dotCheck TCols.denom VSR072.m86) = TR072.t86.raw.drop 1 ++ [512] := by decide +kernel

theorem ok87 : TCols.cols.map (dotCheck TCols.denom VSR072.m87) = TR072.t87.raw.drop 1 ++ [410] := by decide +kernel

theorem ok88 : TCols.cols.map (dotCheck TCols.denom VSR072.m88) = TR072.t88.raw.drop 1 ++ [126] := by decide +kernel

theorem ok89 : TCols.cols.map (dotCheck TCols.denom VSR072.m89) = TR072.t89.raw.drop 1 ++ [1199] := by decide +kernel

theorem ok90 : TCols.cols.map (dotCheck TCols.denom VSR072.m90) = TR072.t90.raw.drop 1 ++ [308] := by decide +kernel

theorem ok91 : TCols.cols.map (dotCheck TCols.denom VSR072.m91) = TR072.t91.raw.drop 1 ++ [768] := by decide +kernel

theorem ok92 : TCols.cols.map (dotCheck TCols.denom VSR072.m92) = TR072.t92.raw.drop 1 ++ [1061] := by decide +kernel

theorem ok93 : TCols.cols.map (dotCheck TCols.denom VSR072.m93) = TR072.t93.raw.drop 1 ++ [1141] := by decide +kernel

theorem ok94 : TCols.cols.map (dotCheck TCols.denom VSR072.m94) = TR072.t94.raw.drop 1 ++ [1088] := by decide +kernel

theorem ok95 : TCols.cols.map (dotCheck TCols.denom VSR072.m95) = TR072.t95.raw.drop 1 ++ [511] := by decide +kernel

noncomputable def rows : List (RowCheck 211 TCols.cols TCols.denom) := [⟨VSR072.m72, TR072.t72.raw.drop 1 ++ [1292], ok72⟩, ⟨VSR072.m73, TR072.t73.raw.drop 1 ++ [1088], ok73⟩, ⟨VSR072.m74, TR072.t74.raw.drop 1 ++ [696], ok74⟩, ⟨VSR072.m75, TR072.t75.raw.drop 1 ++ [810], ok75⟩, ⟨VSR072.m76, TR072.t76.raw.drop 1 ++ [47], ok76⟩, ⟨VSR072.m77, TR072.t77.raw.drop 1 ++ [383], ok77⟩, ⟨VSR072.m78, TR072.t78.raw.drop 1 ++ [1145], ok78⟩, ⟨VSR072.m79, TR072.t79.raw.drop 1 ++ [710], ok79⟩, ⟨VSR072.m80, TR072.t80.raw.drop 1 ++ [161], ok80⟩, ⟨VSR072.m81, TR072.t81.raw.drop 1 ++ [579], ok81⟩, ⟨VSR072.m82, TR072.t82.raw.drop 1 ++ [1136], ok82⟩, ⟨VSR072.m83, TR072.t83.raw.drop 1 ++ [406], ok83⟩, ⟨VSR072.m84, TR072.t84.raw.drop 1 ++ [621], ok84⟩, ⟨VSR072.m85, TR072.t85.raw.drop 1 ++ [1318], ok85⟩, ⟨VSR072.m86, TR072.t86.raw.drop 1 ++ [512], ok86⟩, ⟨VSR072.m87, TR072.t87.raw.drop 1 ++ [410], ok87⟩, ⟨VSR072.m88, TR072.t88.raw.drop 1 ++ [126], ok88⟩, ⟨VSR072.m89, TR072.t89.raw.drop 1 ++ [1199], ok89⟩, ⟨VSR072.m90, TR072.t90.raw.drop 1 ++ [308], ok90⟩, ⟨VSR072.m91, TR072.t91.raw.drop 1 ++ [768], ok91⟩, ⟨VSR072.m92, TR072.t92.raw.drop 1 ++ [1061], ok92⟩, ⟨VSR072.m93, TR072.t93.raw.drop 1 ++ [1141], ok93⟩, ⟨VSR072.m94, TR072.t94.raw.drop 1 ++ [1088], ok94⟩, ⟨VSR072.m95, TR072.t95.raw.drop 1 ++ [511], ok95⟩]

end CatalanCore.GNV.Witness.SeedPlus.MTR072
