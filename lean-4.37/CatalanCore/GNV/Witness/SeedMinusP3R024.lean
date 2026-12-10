module

public import CatalanCore.GNV.Witness.SeedMinusRRows024
public import CatalanCore.GNV.Witness.SeedMinusTData
public import CatalanCore.GNV.Witness.SeedMinusTRowsRaw

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P3R024

noncomputable def out24 : List ℕ := TRowsRaw.row24.drop 1 ++ [621]
theorem check24 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r24) = out24 := by
  decide +kernel

noncomputable def out25 : List ℕ := TRowsRaw.row25.drop 1 ++ [399]
theorem check25 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r25) = out25 := by
  decide +kernel

noncomputable def out26 : List ℕ := TRowsRaw.row26.drop 1 ++ [360]
theorem check26 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r26) = out26 := by
  decide +kernel

noncomputable def out27 : List ℕ := TRowsRaw.row27.drop 1 ++ [806]
theorem check27 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r27) = out27 := by
  decide +kernel

noncomputable def out28 : List ℕ := TRowsRaw.row28.drop 1 ++ [392]
theorem check28 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r28) = out28 := by
  decide +kernel

noncomputable def out29 : List ℕ := TRowsRaw.row29.drop 1 ++ [644]
theorem check29 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r29) = out29 := by
  decide +kernel

noncomputable def out30 : List ℕ := TRowsRaw.row30.drop 1 ++ [1161]
theorem check30 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r30) = out30 := by
  decide +kernel

noncomputable def out31 : List ℕ := TRowsRaw.row31.drop 1 ++ [554]
theorem check31 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r31) = out31 := by
  decide +kernel

noncomputable def out32 : List ℕ := TRowsRaw.row32.drop 1 ++ [233]
theorem check32 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r32) = out32 := by
  decide +kernel

noncomputable def out33 : List ℕ := TRowsRaw.row33.drop 1 ++ [17]
theorem check33 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r33) = out33 := by
  decide +kernel

noncomputable def out34 : List ℕ := TRowsRaw.row34.drop 1 ++ [1120]
theorem check34 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r34) = out34 := by
  decide +kernel

noncomputable def out35 : List ℕ := TRowsRaw.row35.drop 1 ++ [440]
theorem check35 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r35) = out35 := by
  decide +kernel

noncomputable def out36 : List ℕ := TRowsRaw.row36.drop 1 ++ [1095]
theorem check36 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r36) = out36 := by
  decide +kernel

noncomputable def out37 : List ℕ := TRowsRaw.row37.drop 1 ++ [35]
theorem check37 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r37) = out37 := by
  decide +kernel

noncomputable def out38 : List ℕ := TRowsRaw.row38.drop 1 ++ [1120]
theorem check38 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r38) = out38 := by
  decide +kernel

noncomputable def out39 : List ℕ := TRowsRaw.row39.drop 1 ++ [996]
theorem check39 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r39) = out39 := by
  decide +kernel

noncomputable def out40 : List ℕ := TRowsRaw.row40.drop 1 ++ [1271]
theorem check40 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r40) = out40 := by
  decide +kernel

noncomputable def out41 : List ℕ := TRowsRaw.row41.drop 1 ++ [679]
theorem check41 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r41) = out41 := by
  decide +kernel

noncomputable def out42 : List ℕ := TRowsRaw.row42.drop 1 ++ [1027]
theorem check42 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r42) = out42 := by
  decide +kernel

noncomputable def out43 : List ℕ := TRowsRaw.row43.drop 1 ++ [363]
theorem check43 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r43) = out43 := by
  decide +kernel

noncomputable def out44 : List ℕ := TRowsRaw.row44.drop 1 ++ [992]
theorem check44 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r44) = out44 := by
  decide +kernel

noncomputable def out45 : List ℕ := TRowsRaw.row45.drop 1 ++ [196]
theorem check45 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r45) = out45 := by
  decide +kernel

noncomputable def out46 : List ℕ := TRowsRaw.row46.drop 1 ++ [97]
theorem check46 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r46) = out46 := by
  decide +kernel

noncomputable def out47 : List ℕ := TRowsRaw.row47.drop 1 ++ [952]
theorem check47 : TData.cols.map (dotCheck (radix ^ 210) RRows024.r47) = out47 := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P3R024
