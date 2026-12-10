module

public import CatalanCore.GNV.Witness.SeedMinusRRows192
public import CatalanCore.GNV.Witness.SeedMinusTData
public import CatalanCore.GNV.Witness.SeedMinusTRowsRaw

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P3R192

noncomputable def out192 : List ℕ := TRowsRaw.row192.drop 1 ++ [689]
theorem check192 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r192) = out192 := by
  decide +kernel

noncomputable def out193 : List ℕ := TRowsRaw.row193.drop 1 ++ [724]
theorem check193 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r193) = out193 := by
  decide +kernel

noncomputable def out194 : List ℕ := TRowsRaw.row194.drop 1 ++ [637]
theorem check194 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r194) = out194 := by
  decide +kernel

noncomputable def out195 : List ℕ := TRowsRaw.row195.drop 1 ++ [716]
theorem check195 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r195) = out195 := by
  decide +kernel

noncomputable def out196 : List ℕ := TRowsRaw.row196.drop 1 ++ [497]
theorem check196 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r196) = out196 := by
  decide +kernel

noncomputable def out197 : List ℕ := TRowsRaw.row197.drop 1 ++ [328]
theorem check197 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r197) = out197 := by
  decide +kernel

noncomputable def out198 : List ℕ := TRowsRaw.row198.drop 1 ++ [933]
theorem check198 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r198) = out198 := by
  decide +kernel

noncomputable def out199 : List ℕ := TRowsRaw.row199.drop 1 ++ [626]
theorem check199 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r199) = out199 := by
  decide +kernel

noncomputable def out200 : List ℕ := TRowsRaw.row200.drop 1 ++ [1365]
theorem check200 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r200) = out200 := by
  decide +kernel

noncomputable def out201 : List ℕ := TRowsRaw.row201.drop 1 ++ [502]
theorem check201 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r201) = out201 := by
  decide +kernel

noncomputable def out202 : List ℕ := TRowsRaw.row202.drop 1 ++ [1272]
theorem check202 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r202) = out202 := by
  decide +kernel

noncomputable def out203 : List ℕ := TRowsRaw.row203.drop 1 ++ [1277]
theorem check203 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r203) = out203 := by
  decide +kernel

noncomputable def out204 : List ℕ := TRowsRaw.row204.drop 1 ++ [516]
theorem check204 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r204) = out204 := by
  decide +kernel

noncomputable def out205 : List ℕ := TRowsRaw.row205.drop 1 ++ [1252]
theorem check205 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r205) = out205 := by
  decide +kernel

noncomputable def out206 : List ℕ := TRowsRaw.row206.drop 1 ++ [1135]
theorem check206 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r206) = out206 := by
  decide +kernel

noncomputable def out207 : List ℕ := TRowsRaw.row207.drop 1 ++ [74]
theorem check207 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r207) = out207 := by
  decide +kernel

noncomputable def out208 : List ℕ := TRowsRaw.row208.drop 1 ++ [1323]
theorem check208 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r208) = out208 := by
  decide +kernel

noncomputable def out209 : List ℕ := TRowsRaw.row209.drop 1 ++ [97]
theorem check209 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r209) = out209 := by
  decide +kernel

noncomputable def out210 : List ℕ := TRowsRaw.row210.drop 1 ++ [1355]
theorem check210 : TData.cols.map (dotCheck (radix ^ 210) RRows192.r210) = out210 := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P3R192
