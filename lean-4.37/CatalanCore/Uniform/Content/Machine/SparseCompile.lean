module

public import CatalanCore.Uniform.Content.Machine.SparseCompilerCore
import all CatalanCore.Uniform.Content.Machine.SparseCompilerCore
import all CatalanCore.Uniform.Content.Machine.SparseScalarControl
import all CatalanCore.Uniform.Content.Machine.SparsePivotDispatch

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity

private def GExpr.SparseCompile.pivotRuns (skip : Bool) (env : List ℤ) (lo hi : ℚ) (E : GExpr) :
    List (GExpr.HeadCompile.Run Form) :=
  match GExpr.PivotDispatch.compile? GExpr.ScalarControl.compileAt skip env lo hi E with
  | some rs => rs
  | none => GExpr.ScalarControl.compileAt skip env lo hi E

private def GExpr.SparseCompile.headDispatch (E : GExpr) (X U : ℚ) : List GuardedAffineTerm :=
  if 0<U ∧ 1/U<X then
    (GExpr.SparseCompile.pivotRuns true [] (1/U) X E).map GExpr.HeadCompile.term
  else []

def GExpr.compileHeadSparse (E : GExpr) (X U : ℚ) : List GuardedAffineTerm :=
  match GExpr.SparseCompile.readPacket? E with
  | none => GExpr.SparseCompile.headDispatch E X U
  | some packet => packet.head X U

end CatalanCore.Uniform.Content.Generic.UR
