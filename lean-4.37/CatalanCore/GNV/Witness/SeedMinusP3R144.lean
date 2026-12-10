module

public import CatalanCore.GNV.Witness.SeedMinusRRows144
public import CatalanCore.GNV.Witness.SeedMinusTData
public import CatalanCore.GNV.Witness.SeedMinusTRowsRaw

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P3R144

noncomputable def out144 : List ℕ := TRowsRaw.row144.drop 1 ++ [442]
theorem check144 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r144) = out144 := by
  decide +kernel

noncomputable def out145 : List ℕ := TRowsRaw.row145.drop 1 ++ [216]
theorem check145 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r145) = out145 := by
  decide +kernel

noncomputable def out146 : List ℕ := TRowsRaw.row146.drop 1 ++ [1425]
theorem check146 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r146) = out146 := by
  decide +kernel

noncomputable def out147 : List ℕ := TRowsRaw.row147.drop 1 ++ [941]
theorem check147 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r147) = out147 := by
  decide +kernel

noncomputable def out148 : List ℕ := TRowsRaw.row148.drop 1 ++ [77]
theorem check148 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r148) = out148 := by
  decide +kernel

noncomputable def out149 : List ℕ := TRowsRaw.row149.drop 1 ++ [1167]
theorem check149 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r149) = out149 := by
  decide +kernel

noncomputable def out150 : List ℕ := TRowsRaw.row150.drop 1 ++ [752]
theorem check150 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r150) = out150 := by
  decide +kernel

noncomputable def out151 : List ℕ := TRowsRaw.row151.drop 1 ++ [1415]
theorem check151 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r151) = out151 := by
  decide +kernel

noncomputable def out152 : List ℕ := TRowsRaw.row152.drop 1 ++ [92]
theorem check152 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r152) = out152 := by
  decide +kernel

noncomputable def out153 : List ℕ := TRowsRaw.row153.drop 1 ++ [538]
theorem check153 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r153) = out153 := by
  decide +kernel

noncomputable def out154 : List ℕ := TRowsRaw.row154.drop 1 ++ [423]
theorem check154 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r154) = out154 := by
  decide +kernel

noncomputable def out155 : List ℕ := TRowsRaw.row155.drop 1 ++ [496]
theorem check155 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r155) = out155 := by
  decide +kernel

noncomputable def out156 : List ℕ := TRowsRaw.row156.drop 1 ++ [1155]
theorem check156 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r156) = out156 := by
  decide +kernel

noncomputable def out157 : List ℕ := TRowsRaw.row157.drop 1 ++ [1210]
theorem check157 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r157) = out157 := by
  decide +kernel

noncomputable def out158 : List ℕ := TRowsRaw.row158.drop 1 ++ [638]
theorem check158 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r158) = out158 := by
  decide +kernel

noncomputable def out159 : List ℕ := TRowsRaw.row159.drop 1 ++ [1153]
theorem check159 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r159) = out159 := by
  decide +kernel

noncomputable def out160 : List ℕ := TRowsRaw.row160.drop 1 ++ [785]
theorem check160 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r160) = out160 := by
  decide +kernel

noncomputable def out161 : List ℕ := TRowsRaw.row161.drop 1 ++ [908]
theorem check161 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r161) = out161 := by
  decide +kernel

noncomputable def out162 : List ℕ := TRowsRaw.row162.drop 1 ++ [1202]
theorem check162 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r162) = out162 := by
  decide +kernel

noncomputable def out163 : List ℕ := TRowsRaw.row163.drop 1 ++ [102]
theorem check163 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r163) = out163 := by
  decide +kernel

noncomputable def out164 : List ℕ := TRowsRaw.row164.drop 1 ++ [831]
theorem check164 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r164) = out164 := by
  decide +kernel

noncomputable def out165 : List ℕ := TRowsRaw.row165.drop 1 ++ [1266]
theorem check165 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r165) = out165 := by
  decide +kernel

noncomputable def out166 : List ℕ := TRowsRaw.row166.drop 1 ++ [513]
theorem check166 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r166) = out166 := by
  decide +kernel

noncomputable def out167 : List ℕ := TRowsRaw.row167.drop 1 ++ [28]
theorem check167 : TData.cols.map (dotCheck (radix ^ 210) RRows144.r167) = out167 := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P3R144
