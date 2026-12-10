module

public import CatalanCore.GNV.Witness.SeedMinusRRows096
public import CatalanCore.GNV.Witness.SeedMinusTData
public import CatalanCore.GNV.Witness.SeedMinusTRowsRaw

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P3R096

noncomputable def out96 : List ℕ := TRowsRaw.row96.drop 1 ++ [1350]
theorem check96 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r96) = out96 := by
  decide +kernel

noncomputable def out97 : List ℕ := TRowsRaw.row97.drop 1 ++ [407]
theorem check97 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r97) = out97 := by
  decide +kernel

noncomputable def out98 : List ℕ := TRowsRaw.row98.drop 1 ++ [1011]
theorem check98 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r98) = out98 := by
  decide +kernel

noncomputable def out99 : List ℕ := TRowsRaw.row99.drop 1 ++ [1077]
theorem check99 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r99) = out99 := by
  decide +kernel

noncomputable def out100 : List ℕ := TRowsRaw.row100.drop 1 ++ [1314]
theorem check100 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r100) = out100 := by
  decide +kernel

noncomputable def out101 : List ℕ := TRowsRaw.row101.drop 1 ++ [1011]
theorem check101 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r101) = out101 := by
  decide +kernel

noncomputable def out102 : List ℕ := TRowsRaw.row102.drop 1 ++ [1127]
theorem check102 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r102) = out102 := by
  decide +kernel

noncomputable def out103 : List ℕ := TRowsRaw.row103.drop 1 ++ [1283]
theorem check103 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r103) = out103 := by
  decide +kernel

noncomputable def out104 : List ℕ := TRowsRaw.row104.drop 1 ++ [396]
theorem check104 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r104) = out104 := by
  decide +kernel

noncomputable def out105 : List ℕ := TRowsRaw.row105.drop 1 ++ [1336]
theorem check105 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r105) = out105 := by
  decide +kernel

noncomputable def out106 : List ℕ := TRowsRaw.row106.drop 1 ++ [137]
theorem check106 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r106) = out106 := by
  decide +kernel

noncomputable def out107 : List ℕ := TRowsRaw.row107.drop 1 ++ [1344]
theorem check107 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r107) = out107 := by
  decide +kernel

noncomputable def out108 : List ℕ := TRowsRaw.row108.drop 1 ++ [1115]
theorem check108 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r108) = out108 := by
  decide +kernel

noncomputable def out109 : List ℕ := TRowsRaw.row109.drop 1 ++ [197]
theorem check109 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r109) = out109 := by
  decide +kernel

noncomputable def out110 : List ℕ := TRowsRaw.row110.drop 1 ++ [1362]
theorem check110 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r110) = out110 := by
  decide +kernel

noncomputable def out111 : List ℕ := TRowsRaw.row111.drop 1 ++ [636]
theorem check111 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r111) = out111 := by
  decide +kernel

noncomputable def out112 : List ℕ := TRowsRaw.row112.drop 1 ++ [1003]
theorem check112 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r112) = out112 := by
  decide +kernel

noncomputable def out113 : List ℕ := TRowsRaw.row113.drop 1 ++ [1307]
theorem check113 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r113) = out113 := by
  decide +kernel

noncomputable def out114 : List ℕ := TRowsRaw.row114.drop 1 ++ [1304]
theorem check114 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r114) = out114 := by
  decide +kernel

noncomputable def out115 : List ℕ := TRowsRaw.row115.drop 1 ++ [576]
theorem check115 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r115) = out115 := by
  decide +kernel

noncomputable def out116 : List ℕ := TRowsRaw.row116.drop 1 ++ [729]
theorem check116 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r116) = out116 := by
  decide +kernel

noncomputable def out117 : List ℕ := TRowsRaw.row117.drop 1 ++ [406]
theorem check117 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r117) = out117 := by
  decide +kernel

noncomputable def out118 : List ℕ := TRowsRaw.row118.drop 1 ++ [802]
theorem check118 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r118) = out118 := by
  decide +kernel

noncomputable def out119 : List ℕ := TRowsRaw.row119.drop 1 ++ [562]
theorem check119 : TData.cols.map (dotCheck (radix ^ 210) RRows096.r119) = out119 := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P3R096
