module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailPhase
public import CatalanCore.Uniform.Content.Machine.IntEval.IntRun

/-! # Decidable equality on the integer evaluator's data (one shared module)

Every `deriving instance DecidableEq` for an imported integer-evaluator type lives here, so there
is never a second instance.  Used by the call tables (`MemoCall`) and the band checks.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval

deriving instance DecidableEq for Pt
deriving instance DecidableEq for R
deriving instance DecidableEq for Tail.ISpan
deriving instance DecidableEq for Tail.Sc
deriving instance DecidableEq for Tail.IPc

end CatalanCore.Uniform.Content.Generic.UR.IntEval
