module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

/-- The read consumes integer valuations using Mathlib's executable
maximum-power division on the rational numerator and denominator. -/
def irReadVal (p : ℕ) (q : ℚ) : ℤ :=
  (p.maxPowDvdDiv q.num.natAbs).1 - (p.maxPowDvdDiv q.den).1

theorem ir_read_val_eq (p : ℕ) (q : ℚ) : irReadVal p q = padicValRat p q := by
  change (padicValNat p q.num.natAbs : ℤ) - padicValNat p q.den = _
  rw [padicValRat_def, padicValInt, Nat.padicValNat_def, Nat.padicValNat_def]

end CatalanCore.Uniform.Content.Generic.UR
