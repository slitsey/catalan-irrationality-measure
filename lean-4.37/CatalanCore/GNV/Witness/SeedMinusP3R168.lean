module

public import CatalanCore.GNV.Witness.SeedMinusRRows168
public import CatalanCore.GNV.Witness.SeedMinusTData
public import CatalanCore.GNV.Witness.SeedMinusTRowsRaw

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P3R168

noncomputable def out168 : List ℕ := TRowsRaw.row168.drop 1 ++ [158]
theorem check168 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r168) = out168 := by
  decide +kernel

noncomputable def out169 : List ℕ := TRowsRaw.row169.drop 1 ++ [520]
theorem check169 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r169) = out169 := by
  decide +kernel

noncomputable def out170 : List ℕ := TRowsRaw.row170.drop 1 ++ [698]
theorem check170 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r170) = out170 := by
  decide +kernel

noncomputable def out171 : List ℕ := TRowsRaw.row171.drop 1 ++ [656]
theorem check171 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r171) = out171 := by
  decide +kernel

noncomputable def out172 : List ℕ := TRowsRaw.row172.drop 1 ++ [1242]
theorem check172 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r172) = out172 := by
  decide +kernel

noncomputable def out173 : List ℕ := TRowsRaw.row173.drop 1 ++ [1064]
theorem check173 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r173) = out173 := by
  decide +kernel

noncomputable def out174 : List ℕ := TRowsRaw.row174.drop 1 ++ [259]
theorem check174 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r174) = out174 := by
  decide +kernel

noncomputable def out175 : List ℕ := TRowsRaw.row175.drop 1 ++ [1402]
theorem check175 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r175) = out175 := by
  decide +kernel

noncomputable def out176 : List ℕ := TRowsRaw.row176.drop 1 ++ [510]
theorem check176 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r176) = out176 := by
  decide +kernel

noncomputable def out177 : List ℕ := TRowsRaw.row177.drop 1 ++ [1302]
theorem check177 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r177) = out177 := by
  decide +kernel

noncomputable def out178 : List ℕ := TRowsRaw.row178.drop 1 ++ [1129]
theorem check178 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r178) = out178 := by
  decide +kernel

noncomputable def out179 : List ℕ := TRowsRaw.row179.drop 1 ++ [600]
theorem check179 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r179) = out179 := by
  decide +kernel

noncomputable def out180 : List ℕ := TRowsRaw.row180.drop 1 ++ [422]
theorem check180 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r180) = out180 := by
  decide +kernel

noncomputable def out181 : List ℕ := TRowsRaw.row181.drop 1 ++ [380]
theorem check181 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r181) = out181 := by
  decide +kernel

noncomputable def out182 : List ℕ := TRowsRaw.row182.drop 1 ++ [563]
theorem check182 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r182) = out182 := by
  decide +kernel

noncomputable def out183 : List ℕ := TRowsRaw.row183.drop 1 ++ [345]
theorem check183 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r183) = out183 := by
  decide +kernel

noncomputable def out184 : List ℕ := TRowsRaw.row184.drop 1 ++ [767]
theorem check184 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r184) = out184 := by
  decide +kernel

noncomputable def out185 : List ℕ := TRowsRaw.row185.drop 1 ++ [1267]
theorem check185 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r185) = out185 := by
  decide +kernel

noncomputable def out186 : List ℕ := TRowsRaw.row186.drop 1 ++ [406]
theorem check186 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r186) = out186 := by
  decide +kernel

noncomputable def out187 : List ℕ := TRowsRaw.row187.drop 1 ++ [582]
theorem check187 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r187) = out187 := by
  decide +kernel

noncomputable def out188 : List ℕ := TRowsRaw.row188.drop 1 ++ [741]
theorem check188 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r188) = out188 := by
  decide +kernel

noncomputable def out189 : List ℕ := TRowsRaw.row189.drop 1 ++ [767]
theorem check189 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r189) = out189 := by
  decide +kernel

noncomputable def out190 : List ℕ := TRowsRaw.row190.drop 1 ++ [1134]
theorem check190 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r190) = out190 := by
  decide +kernel

noncomputable def out191 : List ℕ := TRowsRaw.row191.drop 1 ++ [881]
theorem check191 : TData.cols.map (dotCheck (radix ^ 210) RRows168.r191) = out191 := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P3R168
