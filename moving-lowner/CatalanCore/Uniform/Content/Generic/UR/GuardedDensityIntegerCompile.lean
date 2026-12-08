module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityPartition

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

/-- The integer compiler emits exactly the continuum integer on a bounded compact head. -/
theorem IExpr.compile_active (a : IExpr) (B : ℕ) (env : List ℤ) (x : ℝ)
    (hx : 0 < x) (hB : a.FloorBound B env x) :
    Piece.active x (a.compile B env) = [a.cont env x] := by
  induction a with
  | coefficient c => simp [IExpr.compile, IExpr.cont, Piece.active, rootGuard]
  | floor a => exact floorPieces_active B env a x hx hB
  | add a b iha ihb =>
      obtain ⟨ha, hb⟩ := hB
      simp [IExpr.compile, IExpr.cont, Piece.active_pair, iha ha, ihb hb]
  | neg a iha =>
      simp [IExpr.compile, IExpr.cont, Piece.active_map, iha hB]
  | mul a b iha ihb =>
      obtain ⟨ha, hb⟩ := hB
      simp [IExpr.compile, IExpr.cont, Piece.active_pair, iha ha, ihb hb]
  | mod a m iha =>
      simp [IExpr.compile, IExpr.cont, Piece.active_map, iha hB]

#print axioms IExpr.compile_active

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
