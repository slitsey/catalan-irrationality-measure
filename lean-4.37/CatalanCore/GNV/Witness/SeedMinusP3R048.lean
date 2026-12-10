module

public import CatalanCore.GNV.Witness.SeedMinusRRows048
public import CatalanCore.GNV.Witness.SeedMinusTData
public import CatalanCore.GNV.Witness.SeedMinusTRowsRaw

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P3R048

noncomputable def out48 : List ℕ := TRowsRaw.row48.drop 1 ++ [1425]
theorem check48 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r48) = out48 := by
  decide +kernel

noncomputable def out49 : List ℕ := TRowsRaw.row49.drop 1 ++ [1263]
theorem check49 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r49) = out49 := by
  decide +kernel

noncomputable def out50 : List ℕ := TRowsRaw.row50.drop 1 ++ [1021]
theorem check50 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r50) = out50 := by
  decide +kernel

noncomputable def out51 : List ℕ := TRowsRaw.row51.drop 1 ++ [125]
theorem check51 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r51) = out51 := by
  decide +kernel

noncomputable def out52 : List ℕ := TRowsRaw.row52.drop 1 ++ [894]
theorem check52 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r52) = out52 := by
  decide +kernel

noncomputable def out53 : List ℕ := TRowsRaw.row53.drop 1 ++ [124]
theorem check53 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r53) = out53 := by
  decide +kernel

noncomputable def out54 : List ℕ := TRowsRaw.row54.drop 1 ++ [54]
theorem check54 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r54) = out54 := by
  decide +kernel

noncomputable def out55 : List ℕ := TRowsRaw.row55.drop 1 ++ [1123]
theorem check55 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r55) = out55 := by
  decide +kernel

noncomputable def out56 : List ℕ := TRowsRaw.row56.drop 1 ++ [1354]
theorem check56 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r56) = out56 := by
  decide +kernel

noncomputable def out57 : List ℕ := TRowsRaw.row57.drop 1 ++ [180]
theorem check57 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r57) = out57 := by
  decide +kernel

noncomputable def out58 : List ℕ := TRowsRaw.row58.drop 1 ++ [269]
theorem check58 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r58) = out58 := by
  decide +kernel

noncomputable def out59 : List ℕ := TRowsRaw.row59.drop 1 ++ [24]
theorem check59 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r59) = out59 := by
  decide +kernel

noncomputable def out60 : List ℕ := TRowsRaw.row60.drop 1 ++ [863]
theorem check60 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r60) = out60 := by
  decide +kernel

noncomputable def out61 : List ℕ := TRowsRaw.row61.drop 1 ++ [235]
theorem check61 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r61) = out61 := by
  decide +kernel

noncomputable def out62 : List ℕ := TRowsRaw.row62.drop 1 ++ [161]
theorem check62 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r62) = out62 := by
  decide +kernel

noncomputable def out63 : List ℕ := TRowsRaw.row63.drop 1 ++ [803]
theorem check63 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r63) = out63 := by
  decide +kernel

noncomputable def out64 : List ℕ := TRowsRaw.row64.drop 1 ++ [159]
theorem check64 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r64) = out64 := by
  decide +kernel

noncomputable def out65 : List ℕ := TRowsRaw.row65.drop 1 ++ [1140]
theorem check65 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r65) = out65 := by
  decide +kernel

noncomputable def out66 : List ℕ := TRowsRaw.row66.drop 1 ++ [1205]
theorem check66 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r66) = out66 := by
  decide +kernel

noncomputable def out67 : List ℕ := TRowsRaw.row67.drop 1 ++ [1139]
theorem check67 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r67) = out67 := by
  decide +kernel

noncomputable def out68 : List ℕ := TRowsRaw.row68.drop 1 ++ [217]
theorem check68 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r68) = out68 := by
  decide +kernel

noncomputable def out69 : List ℕ := TRowsRaw.row69.drop 1 ++ [843]
theorem check69 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r69) = out69 := by
  decide +kernel

noncomputable def out70 : List ℕ := TRowsRaw.row70.drop 1 ++ [909]
theorem check70 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r70) = out70 := by
  decide +kernel

noncomputable def out71 : List ℕ := TRowsRaw.row71.drop 1 ++ [625]
theorem check71 : TData.cols.map (dotCheck (radix ^ 210) RRows048.r71) = out71 := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P3R048
