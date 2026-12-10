module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntHead
public import CatalanCore.Uniform.Content.Machine.IntEval.IntTail
public import CatalanCore.Uniform.Content.Machine.Assembly

/-! # Integer evaluator, IE9: the drop-in class integrator

`classIntegrateI` is the shared class integrator on the integer-scaled head compiler.
`classIntegrateI_eq : classIntegrateI = classIntegrateC`, so a root's kernel check rewrites through
it and evaluates `classIntegrateI`; no consumer or frozen module is edited.  Both halves are integer:
the head by `compileHeadFastD_eq`, the tail by `tailEmitFastD_eq` (each falls back to the plain
compiler when `D` does not fit, so a wrong `D` costs time, never soundness).
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval

open CatalanCore.Uniform.Content.Generic.UR

/-- The class integrator on the integer head and tail compilers at denominator `D`. -/
def classIntegrateI (D : ℕ) (M : ℕ) (E : ℕ → GExpr) (X : ℚ) : Option ClosedExpr :=
  classIntegrate (compileHeadFastD D) (Tail.tailEmitFastD D) M E X

theorem classIntegrateI_eq {D : ℕ} (hD : 0 < D) : classIntegrateI D = classIntegrateC := by
  funext M E X
  unfold classIntegrateI classIntegrateC
  rw [compileHeadFastD_eq hD, Tail.tailEmitFastD_eq hD]

#print axioms classIntegrateI_eq

end CatalanCore.Uniform.Content.Generic.UR.IntEval
