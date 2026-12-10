module

public import CatalanCore.GNV.Witness.SeedMinusBRows000
public import CatalanCore.GNV.Witness.SeedMinusBRows024
public import CatalanCore.GNV.Witness.SeedMinusBRows048
public import CatalanCore.GNV.Witness.SeedMinusBRows072
public import CatalanCore.GNV.Witness.SeedMinusBRows096
public import CatalanCore.GNV.Witness.SeedMinusBRows120
public import CatalanCore.GNV.Witness.SeedMinusBRows144
public import CatalanCore.GNV.Witness.SeedMinusBRows168
public import CatalanCore.GNV.Witness.SeedMinusBRows192
public import CatalanCore.GNV.Witness.SeedMinusBRows216

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.BData

noncomputable def rows : List (Vec 232 false) := BRows000.vecs ++ BRows024.vecs ++ BRows048.vecs ++ BRows072.vecs ++ BRows096.vecs ++ BRows120.vecs ++ BRows144.vecs ++ BRows168.vecs ++ BRows192.vecs ++ BRows216.vecs
theorem rows_length : rows.length = 232 := by decide +kernel
noncomputable def rowFn (i : Fin 232) : Vec 232 false := rows[i.val]'(by rw [rows_length]; exact i.isLt)
noncomputable def mat : Matrix (Fin 232) (Fin 232) F := rowMatrix rowFn

end CatalanCore.GNV.Witness.SeedMinus.BData
