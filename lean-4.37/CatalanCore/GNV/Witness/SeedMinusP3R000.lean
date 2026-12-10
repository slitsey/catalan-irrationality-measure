module

public import CatalanCore.GNV.Witness.SeedMinusRRows000
public import CatalanCore.GNV.Witness.SeedMinusTData
public import CatalanCore.GNV.Witness.SeedMinusTRowsRaw

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P3R000

noncomputable def out0 : List ℕ := TRowsRaw.row0.drop 1 ++ [1158]
theorem check0 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r0) = out0 := by
  decide +kernel

noncomputable def out1 : List ℕ := TRowsRaw.row1.drop 1 ++ [1219]
theorem check1 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r1) = out1 := by
  decide +kernel

noncomputable def out2 : List ℕ := TRowsRaw.row2.drop 1 ++ [735]
theorem check2 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r2) = out2 := by
  decide +kernel

noncomputable def out3 : List ℕ := TRowsRaw.row3.drop 1 ++ [213]
theorem check3 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r3) = out3 := by
  decide +kernel

noncomputable def out4 : List ℕ := TRowsRaw.row4.drop 1 ++ [91]
theorem check4 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r4) = out4 := by
  decide +kernel

noncomputable def out5 : List ℕ := TRowsRaw.row5.drop 1 ++ [832]
theorem check5 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r5) = out5 := by
  decide +kernel

noncomputable def out6 : List ℕ := TRowsRaw.row6.drop 1 ++ [611]
theorem check6 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r6) = out6 := by
  decide +kernel

noncomputable def out7 : List ℕ := TRowsRaw.row7.drop 1 ++ [670]
theorem check7 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r7) = out7 := by
  decide +kernel

noncomputable def out8 : List ℕ := TRowsRaw.row8.drop 1 ++ [829]
theorem check8 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r8) = out8 := by
  decide +kernel

noncomputable def out9 : List ℕ := TRowsRaw.row9.drop 1 ++ [313]
theorem check9 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r9) = out9 := by
  decide +kernel

noncomputable def out10 : List ℕ := TRowsRaw.row10.drop 1 ++ [499]
theorem check10 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r10) = out10 := by
  decide +kernel

noncomputable def out11 : List ℕ := TRowsRaw.row11.drop 1 ++ [809]
theorem check11 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r11) = out11 := by
  decide +kernel

noncomputable def out12 : List ℕ := TRowsRaw.row12.drop 1 ++ [904]
theorem check12 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r12) = out12 := by
  decide +kernel

noncomputable def out13 : List ℕ := TRowsRaw.row13.drop 1 ++ [960]
theorem check13 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r13) = out13 := by
  decide +kernel

noncomputable def out14 : List ℕ := TRowsRaw.row14.drop 1 ++ [1261]
theorem check14 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r14) = out14 := by
  decide +kernel

noncomputable def out15 : List ℕ := TRowsRaw.row15.drop 1 ++ [386]
theorem check15 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r15) = out15 := by
  decide +kernel

noncomputable def out16 : List ℕ := TRowsRaw.row16.drop 1 ++ [1404]
theorem check16 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r16) = out16 := by
  decide +kernel

noncomputable def out17 : List ℕ := TRowsRaw.row17.drop 1 ++ [1418]
theorem check17 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r17) = out17 := by
  decide +kernel

noncomputable def out18 : List ℕ := TRowsRaw.row18.drop 1 ++ [632]
theorem check18 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r18) = out18 := by
  decide +kernel

noncomputable def out19 : List ℕ := TRowsRaw.row19.drop 1 ++ [1159]
theorem check19 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r19) = out19 := by
  decide +kernel

noncomputable def out20 : List ℕ := TRowsRaw.row20.drop 1 ++ [556]
theorem check20 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r20) = out20 := by
  decide +kernel

noncomputable def out21 : List ℕ := TRowsRaw.row21.drop 1 ++ [809]
theorem check21 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r21) = out21 := by
  decide +kernel

noncomputable def out22 : List ℕ := TRowsRaw.row22.drop 1 ++ [1131]
theorem check22 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r22) = out22 := by
  decide +kernel

noncomputable def out23 : List ℕ := TRowsRaw.row23.drop 1 ++ [617]
theorem check23 : TData.cols.map (dotCheck (radix ^ 210) RRows000.r23) = out23 := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P3R000
