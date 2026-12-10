module

public import CatalanCore.GNV.Witness.SeedMinusRRows000
public import CatalanCore.GNV.Witness.SeedMinusRRows024
public import CatalanCore.GNV.Witness.SeedMinusRRows048
public import CatalanCore.GNV.Witness.SeedMinusRRows072
public import CatalanCore.GNV.Witness.SeedMinusRRows096
public import CatalanCore.GNV.Witness.SeedMinusRRows120
public import CatalanCore.GNV.Witness.SeedMinusRRows144
public import CatalanCore.GNV.Witness.SeedMinusRRows168
public import CatalanCore.GNV.Witness.SeedMinusRRows192

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.RData

noncomputable def rows : List (Vec 211 false) := RRows000.vecs ++ RRows024.vecs ++ RRows048.vecs ++ RRows072.vecs ++ RRows096.vecs ++ RRows120.vecs ++ RRows144.vecs ++ RRows168.vecs ++ RRows192.vecs
theorem rows_length : rows.length = 211 := by decide +kernel
noncomputable def rowFn (i : Fin 211) : Vec 211 false := rows[i.val]'(by rw [rows_length]; exact i.isLt)
noncomputable def mat : Matrix (Fin 211) (Fin 211) F := rowMatrix rowFn

end CatalanCore.GNV.Witness.SeedMinus.RData
