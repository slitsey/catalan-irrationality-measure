module

public import CatalanCore.GNV.Witness.Seed0DataL
public import CatalanCore.GNV.Witness.Seed0DataS
public import CatalanCore.GNV.Witness.Seed0DataMT

@[expose] public section

namespace CatalanCore.GNV.Witness.Seed0

theorem trans_168 : ∀ i ∈ List.range' 168 24, rowDots 232 ((Lrows.drop 21).getD i 0) Scols = dec 211 (Mrows.getD i 0) := by decide +kernel

end CatalanCore.GNV.Witness.Seed0
