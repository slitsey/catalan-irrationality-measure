module

public import CatalanCore.GNV.Witness.Seed0DataB
public import CatalanCore.GNV.Witness.Seed0DataS

@[expose] public section

namespace CatalanCore.GNV.Witness.Seed0

theorem solve_192 : ∀ i ∈ List.range' 192 24, rowDots 232 (Brows.getD i 0) Scols = negURow i := by decide +kernel

end CatalanCore.GNV.Witness.Seed0
