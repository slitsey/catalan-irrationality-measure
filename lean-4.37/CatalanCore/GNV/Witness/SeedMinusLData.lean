module

public import CatalanCore.GNV.Witness.SeedMinusLRows000
public import CatalanCore.GNV.Witness.SeedMinusLRows024
public import CatalanCore.GNV.Witness.SeedMinusLRows048
public import CatalanCore.GNV.Witness.SeedMinusLRows072
public import CatalanCore.GNV.Witness.SeedMinusLRows096
public import CatalanCore.GNV.Witness.SeedMinusLRows120
public import CatalanCore.GNV.Witness.SeedMinusLRows144
public import CatalanCore.GNV.Witness.SeedMinusLRows168
public import CatalanCore.GNV.Witness.SeedMinusLRows192
public import CatalanCore.GNV.Witness.SeedMinusLRows216

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.LData

noncomputable def rows : List (Vec 232 false) := LRows000.vecs ++ LRows024.vecs ++ LRows048.vecs ++ LRows072.vecs ++ LRows096.vecs ++ LRows120.vecs ++ LRows144.vecs ++ LRows168.vecs ++ LRows192.vecs ++ LRows216.vecs
theorem rows_length : rows.length = 232 := by decide +kernel
noncomputable def rowFn (i : Fin 232) : Vec 232 false := rows[i.val]'(by rw [rows_length]; exact i.isLt)
noncomputable def mat : Matrix (Fin 232) (Fin 232) F := rowMatrix rowFn

end CatalanCore.GNV.Witness.SeedMinus.LData
