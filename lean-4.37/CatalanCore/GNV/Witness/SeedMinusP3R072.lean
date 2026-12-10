module

public import CatalanCore.GNV.Witness.SeedMinusRRows072
public import CatalanCore.GNV.Witness.SeedMinusTData
public import CatalanCore.GNV.Witness.SeedMinusTRowsRaw

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P3R072

noncomputable def out72 : List ℕ := TRowsRaw.row72.drop 1 ++ [118]
theorem check72 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r72) = out72 := by
  decide +kernel

noncomputable def out73 : List ℕ := TRowsRaw.row73.drop 1 ++ [1366]
theorem check73 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r73) = out73 := by
  decide +kernel

noncomputable def out74 : List ℕ := TRowsRaw.row74.drop 1 ++ [610]
theorem check74 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r74) = out74 := by
  decide +kernel

noncomputable def out75 : List ℕ := TRowsRaw.row75.drop 1 ++ [523]
theorem check75 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r75) = out75 := by
  decide +kernel

noncomputable def out76 : List ℕ := TRowsRaw.row76.drop 1 ++ [116]
theorem check76 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r76) = out76 := by
  decide +kernel

noncomputable def out77 : List ℕ := TRowsRaw.row77.drop 1 ++ [2]
theorem check77 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r77) = out77 := by
  decide +kernel

noncomputable def out78 : List ℕ := TRowsRaw.row78.drop 1 ++ [1237]
theorem check78 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r78) = out78 := by
  decide +kernel

noncomputable def out79 : List ℕ := TRowsRaw.row79.drop 1 ++ [565]
theorem check79 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r79) = out79 := by
  decide +kernel

noncomputable def out80 : List ℕ := TRowsRaw.row80.drop 1 ++ [426]
theorem check80 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r80) = out80 := by
  decide +kernel

noncomputable def out81 : List ℕ := TRowsRaw.row81.drop 1 ++ [987]
theorem check81 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r81) = out81 := by
  decide +kernel

noncomputable def out82 : List ℕ := TRowsRaw.row82.drop 1 ++ [644]
theorem check82 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r82) = out82 := by
  decide +kernel

noncomputable def out83 : List ℕ := TRowsRaw.row83.drop 1 ++ [470]
theorem check83 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r83) = out83 := by
  decide +kernel

noncomputable def out84 : List ℕ := TRowsRaw.row84.drop 1 ++ [1377]
theorem check84 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r84) = out84 := by
  decide +kernel

noncomputable def out85 : List ℕ := TRowsRaw.row85.drop 1 ++ [1262]
theorem check85 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r85) = out85 := by
  decide +kernel

noncomputable def out86 : List ℕ := TRowsRaw.row86.drop 1 ++ [1104]
theorem check86 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r86) = out86 := by
  decide +kernel

noncomputable def out87 : List ℕ := TRowsRaw.row87.drop 1 ++ [167]
theorem check87 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r87) = out87 := by
  decide +kernel

noncomputable def out88 : List ℕ := TRowsRaw.row88.drop 1 ++ [946]
theorem check88 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r88) = out88 := by
  decide +kernel

noncomputable def out89 : List ℕ := TRowsRaw.row89.drop 1 ++ [660]
theorem check89 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r89) = out89 := by
  decide +kernel

noncomputable def out90 : List ℕ := TRowsRaw.row90.drop 1 ++ [1167]
theorem check90 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r90) = out90 := by
  decide +kernel

noncomputable def out91 : List ℕ := TRowsRaw.row91.drop 1 ++ [491]
theorem check91 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r91) = out91 := by
  decide +kernel

noncomputable def out92 : List ℕ := TRowsRaw.row92.drop 1 ++ [1186]
theorem check92 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r92) = out92 := by
  decide +kernel

noncomputable def out93 : List ℕ := TRowsRaw.row93.drop 1 ++ [461]
theorem check93 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r93) = out93 := by
  decide +kernel

noncomputable def out94 : List ℕ := TRowsRaw.row94.drop 1 ++ [583]
theorem check94 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r94) = out94 := by
  decide +kernel

noncomputable def out95 : List ℕ := TRowsRaw.row95.drop 1 ++ [443]
theorem check95 : TData.cols.map (dotCheck (radix ^ 210) RRows072.r95) = out95 := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P3R072
