module

public import CatalanCore.GNV.Witness.Seed0DataB
public import CatalanCore.GNV.Witness.Seed0DataLUB

@[expose] public section

namespace CatalanCore.GNV.Witness.Seed0

theorem baselu_216 : ∀ i ∈ List.range' 216 16, rowDots 232 (LBrows.getD i 0) UBcols = dec 232 (Brows.getD (permN i) 0) := by decide +kernel

end CatalanCore.GNV.Witness.Seed0
