module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# The matrix size of a design at scale `n`

A design of size `H` (the point form's `H`, the number of rows per unit of the scale) has the `matSize H n × matSize H n`
read-off matrix at scale `n`.  The special-prime rates (C48) and the density chain (C44) both read the
determinant at this one size, so the rates and the integrated density refer to the same matrices.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

/-- The matrix size `⌊H n⌋` of a design of size `H` at scale `n`. -/
def matSize (H : ℚ) (n : ℕ) : ℕ := ⌊H * n⌋₊

lemma matSize_le (H : ℚ) (hH : 0 ≤ H) (n : ℕ) : (matSize H n : ℚ) ≤ H * n :=
  Nat.floor_le (mul_nonneg hH (Nat.cast_nonneg n))

lemma lt_matSize_add_one (H : ℚ) (n : ℕ) : H * n < matSize H n + 1 :=
  Nat.lt_floor_add_one _

end CatalanCore.Uniform.Content.Generic.UR
