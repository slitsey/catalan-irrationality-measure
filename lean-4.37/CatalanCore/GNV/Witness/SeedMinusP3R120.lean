module

public import CatalanCore.GNV.Witness.SeedMinusRRows120
public import CatalanCore.GNV.Witness.SeedMinusTData
public import CatalanCore.GNV.Witness.SeedMinusTRowsRaw

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P3R120

noncomputable def out120 : List ℕ := TRowsRaw.row120.drop 1 ++ [1030]
theorem check120 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r120) = out120 := by
  decide +kernel

noncomputable def out121 : List ℕ := TRowsRaw.row121.drop 1 ++ [164]
theorem check121 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r121) = out121 := by
  decide +kernel

noncomputable def out122 : List ℕ := TRowsRaw.row122.drop 1 ++ [1205]
theorem check122 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r122) = out122 := by
  decide +kernel

noncomputable def out123 : List ℕ := TRowsRaw.row123.drop 1 ++ [1352]
theorem check123 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r123) = out123 := by
  decide +kernel

noncomputable def out124 : List ℕ := TRowsRaw.row124.drop 1 ++ [266]
theorem check124 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r124) = out124 := by
  decide +kernel

noncomputable def out125 : List ℕ := TRowsRaw.row125.drop 1 ++ [1143]
theorem check125 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r125) = out125 := by
  decide +kernel

noncomputable def out126 : List ℕ := TRowsRaw.row126.drop 1 ++ [278]
theorem check126 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r126) = out126 := by
  decide +kernel

noncomputable def out127 : List ℕ := TRowsRaw.row127.drop 1 ++ [273]
theorem check127 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r127) = out127 := by
  decide +kernel

noncomputable def out128 : List ℕ := TRowsRaw.row128.drop 1 ++ [1176]
theorem check128 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r128) = out128 := by
  decide +kernel

noncomputable def out129 : List ℕ := TRowsRaw.row129.drop 1 ++ [613]
theorem check129 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r129) = out129 := by
  decide +kernel

noncomputable def out130 : List ℕ := TRowsRaw.row130.drop 1 ++ [489]
theorem check130 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r130) = out130 := by
  decide +kernel

noncomputable def out131 : List ℕ := TRowsRaw.row131.drop 1 ++ [883]
theorem check131 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r131) = out131 := by
  decide +kernel

noncomputable def out132 : List ℕ := TRowsRaw.row132.drop 1 ++ [1221]
theorem check132 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r132) = out132 := by
  decide +kernel

noncomputable def out133 : List ℕ := TRowsRaw.row133.drop 1 ++ [703]
theorem check133 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r133) = out133 := by
  decide +kernel

noncomputable def out134 : List ℕ := TRowsRaw.row134.drop 1 ++ [1086]
theorem check134 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r134) = out134 := by
  decide +kernel

noncomputable def out135 : List ℕ := TRowsRaw.row135.drop 1 ++ [441]
theorem check135 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r135) = out135 := by
  decide +kernel

noncomputable def out136 : List ℕ := TRowsRaw.row136.drop 1 ++ [437]
theorem check136 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r136) = out136 := by
  decide +kernel

noncomputable def out137 : List ℕ := TRowsRaw.row137.drop 1 ++ [376]
theorem check137 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r137) = out137 := by
  decide +kernel

noncomputable def out138 : List ℕ := TRowsRaw.row138.drop 1 ++ [790]
theorem check138 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r138) = out138 := by
  decide +kernel

noncomputable def out139 : List ℕ := TRowsRaw.row139.drop 1 ++ [276]
theorem check139 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r139) = out139 := by
  decide +kernel

noncomputable def out140 : List ℕ := TRowsRaw.row140.drop 1 ++ [611]
theorem check140 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r140) = out140 := by
  decide +kernel

noncomputable def out141 : List ℕ := TRowsRaw.row141.drop 1 ++ [1115]
theorem check141 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r141) = out141 := by
  decide +kernel

noncomputable def out142 : List ℕ := TRowsRaw.row142.drop 1 ++ [780]
theorem check142 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r142) = out142 := by
  decide +kernel

noncomputable def out143 : List ℕ := TRowsRaw.row143.drop 1 ++ [1273]
theorem check143 : TData.cols.map (dotCheck (radix ^ 210) RRows120.r143) = out143 := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P3R120
