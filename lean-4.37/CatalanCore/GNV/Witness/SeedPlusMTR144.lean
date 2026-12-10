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

namespace CatalanCore.GNV.Witness.SeedPlus.MTR144

theorem ok144 : TCols.cols.map (dotCheck TCols.denom VSR144.m144) = TR144.t144.raw.drop 1 ++ [1160] := by decide +kernel

theorem ok145 : TCols.cols.map (dotCheck TCols.denom VSR144.m145) = TR144.t145.raw.drop 1 ++ [534] := by decide +kernel

theorem ok146 : TCols.cols.map (dotCheck TCols.denom VSR144.m146) = TR144.t146.raw.drop 1 ++ [1394] := by decide +kernel

theorem ok147 : TCols.cols.map (dotCheck TCols.denom VSR144.m147) = TR144.t147.raw.drop 1 ++ [421] := by decide +kernel

theorem ok148 : TCols.cols.map (dotCheck TCols.denom VSR144.m148) = TR144.t148.raw.drop 1 ++ [340] := by decide +kernel

theorem ok149 : TCols.cols.map (dotCheck TCols.denom VSR144.m149) = TR144.t149.raw.drop 1 ++ [1134] := by decide +kernel

theorem ok150 : TCols.cols.map (dotCheck TCols.denom VSR144.m150) = TR144.t150.raw.drop 1 ++ [1135] := by decide +kernel

theorem ok151 : TCols.cols.map (dotCheck TCols.denom VSR144.m151) = TR144.t151.raw.drop 1 ++ [1079] := by decide +kernel

theorem ok152 : TCols.cols.map (dotCheck TCols.denom VSR144.m152) = TR144.t152.raw.drop 1 ++ [1239] := by decide +kernel

theorem ok153 : TCols.cols.map (dotCheck TCols.denom VSR144.m153) = TR144.t153.raw.drop 1 ++ [17] := by decide +kernel

theorem ok154 : TCols.cols.map (dotCheck TCols.denom VSR144.m154) = TR144.t154.raw.drop 1 ++ [841] := by decide +kernel

theorem ok155 : TCols.cols.map (dotCheck TCols.denom VSR144.m155) = TR144.t155.raw.drop 1 ++ [347] := by decide +kernel

theorem ok156 : TCols.cols.map (dotCheck TCols.denom VSR144.m156) = TR144.t156.raw.drop 1 ++ [445] := by decide +kernel

theorem ok157 : TCols.cols.map (dotCheck TCols.denom VSR144.m157) = TR144.t157.raw.drop 1 ++ [298] := by decide +kernel

theorem ok158 : TCols.cols.map (dotCheck TCols.denom VSR144.m158) = TR144.t158.raw.drop 1 ++ [599] := by decide +kernel

theorem ok159 : TCols.cols.map (dotCheck TCols.denom VSR144.m159) = TR144.t159.raw.drop 1 ++ [256] := by decide +kernel

theorem ok160 : TCols.cols.map (dotCheck TCols.denom VSR144.m160) = TR144.t160.raw.drop 1 ++ [1303] := by decide +kernel

theorem ok161 : TCols.cols.map (dotCheck TCols.denom VSR144.m161) = TR144.t161.raw.drop 1 ++ [769] := by decide +kernel

theorem ok162 : TCols.cols.map (dotCheck TCols.denom VSR144.m162) = TR144.t162.raw.drop 1 ++ [513] := by decide +kernel

theorem ok163 : TCols.cols.map (dotCheck TCols.denom VSR144.m163) = TR144.t163.raw.drop 1 ++ [935] := by decide +kernel

theorem ok164 : TCols.cols.map (dotCheck TCols.denom VSR144.m164) = TR144.t164.raw.drop 1 ++ [336] := by decide +kernel

theorem ok165 : TCols.cols.map (dotCheck TCols.denom VSR144.m165) = TR144.t165.raw.drop 1 ++ [535] := by decide +kernel

theorem ok166 : TCols.cols.map (dotCheck TCols.denom VSR144.m166) = TR144.t166.raw.drop 1 ++ [809] := by decide +kernel

theorem ok167 : TCols.cols.map (dotCheck TCols.denom VSR144.m167) = TR144.t167.raw.drop 1 ++ [1405] := by decide +kernel

noncomputable def rows : List (RowCheck 211 TCols.cols TCols.denom) := [⟨VSR144.m144, TR144.t144.raw.drop 1 ++ [1160], ok144⟩, ⟨VSR144.m145, TR144.t145.raw.drop 1 ++ [534], ok145⟩, ⟨VSR144.m146, TR144.t146.raw.drop 1 ++ [1394], ok146⟩, ⟨VSR144.m147, TR144.t147.raw.drop 1 ++ [421], ok147⟩, ⟨VSR144.m148, TR144.t148.raw.drop 1 ++ [340], ok148⟩, ⟨VSR144.m149, TR144.t149.raw.drop 1 ++ [1134], ok149⟩, ⟨VSR144.m150, TR144.t150.raw.drop 1 ++ [1135], ok150⟩, ⟨VSR144.m151, TR144.t151.raw.drop 1 ++ [1079], ok151⟩, ⟨VSR144.m152, TR144.t152.raw.drop 1 ++ [1239], ok152⟩, ⟨VSR144.m153, TR144.t153.raw.drop 1 ++ [17], ok153⟩, ⟨VSR144.m154, TR144.t154.raw.drop 1 ++ [841], ok154⟩, ⟨VSR144.m155, TR144.t155.raw.drop 1 ++ [347], ok155⟩, ⟨VSR144.m156, TR144.t156.raw.drop 1 ++ [445], ok156⟩, ⟨VSR144.m157, TR144.t157.raw.drop 1 ++ [298], ok157⟩, ⟨VSR144.m158, TR144.t158.raw.drop 1 ++ [599], ok158⟩, ⟨VSR144.m159, TR144.t159.raw.drop 1 ++ [256], ok159⟩, ⟨VSR144.m160, TR144.t160.raw.drop 1 ++ [1303], ok160⟩, ⟨VSR144.m161, TR144.t161.raw.drop 1 ++ [769], ok161⟩, ⟨VSR144.m162, TR144.t162.raw.drop 1 ++ [513], ok162⟩, ⟨VSR144.m163, TR144.t163.raw.drop 1 ++ [935], ok163⟩, ⟨VSR144.m164, TR144.t164.raw.drop 1 ++ [336], ok164⟩, ⟨VSR144.m165, TR144.t165.raw.drop 1 ++ [535], ok165⟩, ⟨VSR144.m166, TR144.t166.raw.drop 1 ++ [809], ok166⟩, ⟨VSR144.m167, TR144.t167.raw.drop 1 ++ [1405], ok167⟩]

end CatalanCore.GNV.Witness.SeedPlus.MTR144
