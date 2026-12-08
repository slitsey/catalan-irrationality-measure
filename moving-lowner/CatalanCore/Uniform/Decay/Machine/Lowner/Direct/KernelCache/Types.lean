module
public import Mathlib.Data.Rat.Defs
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
/-- Ascending z coefficients, one common dyadic scale, one radius each. -/
structure KernelCache where
  bits : ℕ
  coefficients : List ((ℤ×ℤ)×ℚ)
  deriving Repr
end CatalanCore.Uniform.Decay.Machine.Direct
