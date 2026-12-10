module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedTermsTail

/-! # Decidable equality on tail terms (shared; separate from `IntDeq` so the integer evaluator's
modules do not rebuild).  Root kernel data modules that already declare their own instance
(ClassDRow17/18/19KernelData) do not import this module. -/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

deriving instance DecidableEq for RootAtom
deriving instance DecidableEq for TailCoefficients
deriving instance DecidableEq for RootTailTerm

end CatalanCore.Uniform.Content.Generic.UR
