module

public import CatalanCore.GNV.Witness.HLCommon
public import CatalanCore.GNV.Witness.Seed0Final

/-!
# `hL` for the seed `HLSeed0`

One row at a time against the shared words (`HLCommon`), ten blocks, one declaration each.
-/

@[expose] public section

set_option maxRecDepth 8000
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace CatalanCore.GNV.Witness

open CatalanMeasure.Parametric

def hlSeed0Src (r : ℕ) : List ℕ := decode Seed0.R 232 (Seed0.Lrows.getD r 0)

theorem HLSeed0_b0 : ∀ i ∈ List.range' 0 24, rowL 0 hlSeed0Src i = true := by
  decide +kernel

theorem HLSeed0_b1 : ∀ i ∈ List.range' 24 24, rowL 0 hlSeed0Src i = true := by
  decide +kernel

theorem HLSeed0_b2 : ∀ i ∈ List.range' 48 24, rowL 0 hlSeed0Src i = true := by
  decide +kernel

theorem HLSeed0_b3 : ∀ i ∈ List.range' 72 24, rowL 0 hlSeed0Src i = true := by
  decide +kernel

theorem HLSeed0_b4 : ∀ i ∈ List.range' 96 24, rowL 0 hlSeed0Src i = true := by
  decide +kernel

theorem HLSeed0_b5 : ∀ i ∈ List.range' 120 24, rowL 0 hlSeed0Src i = true := by
  decide +kernel

theorem HLSeed0_b6 : ∀ i ∈ List.range' 144 24, rowL 0 hlSeed0Src i = true := by
  decide +kernel

theorem HLSeed0_b7 : ∀ i ∈ List.range' 168 24, rowL 0 hlSeed0Src i = true := by
  decide +kernel

theorem HLSeed0_b8 : ∀ i ∈ List.range' 192 24, rowL 0 hlSeed0Src i = true := by
  decide +kernel

theorem HLSeed0_b9 : ∀ i ∈ List.range' 216 16, rowL 0 hlSeed0Src i = true := by
  decide +kernel

theorem HLSeed0_rows : ∀ r < 232, rowL 0 hlSeed0Src r = true :=
  rows_of_blocks HLSeed0_b0 HLSeed0_b1 HLSeed0_b2 HLSeed0_b3 HLSeed0_b4 HLSeed0_b5 HLSeed0_b6 HLSeed0_b7 HLSeed0_b8 HLSeed0_b9

theorem seed0_hL (r c : Fin g239.n0) :
    Seed0.Lm r c = lres g239 1429 r.val c +
      (0 : ZMod 1429) * lres g239 1429 (r.val + 1) c := by
  have h := hL_of_rows 0 hlSeed0Src HLSeed0_rows r c
  have e : Seed0.Lm r c = ((((hlSeed0Src r.val).getD c.val 0 : ℕ)) : ZMod 1429) := by
    show ((Seed0.Lrows.getD r.val 0 / Seed0.R ^ c.val % Seed0.R : ℕ) : ZMod 1429) = _
    rw [hlSeed0Src, decode_getD _ _ _ _ (show c.val < 232 from c.isLt)]
    rfl
  rw [e]
  refine h.trans ?_
  rw [Nat.cast_zero]

#print axioms seed0_hL

end CatalanCore.GNV.Witness
