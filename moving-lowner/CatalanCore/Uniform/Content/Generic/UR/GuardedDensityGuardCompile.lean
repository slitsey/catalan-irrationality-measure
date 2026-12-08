module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityIntegerCompile
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityBind

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

theorem active_guard_append (x : ℝ) (as bs : List (List RootAtom)) :
    Piece.active x (guardPieces (as ++ bs)) =
      Piece.active x (guardPieces as) ++ Piece.active x (guardPieces bs) := by
  simp only [guardPieces, List.map_append, Piece.active_append]

theorem gate_singleton (v outcome : Bool) :
    ([v].filterMap fun w => if w = outcome then some () else none) =
      if v = outcome then [()] else [] := by
  cases v <;> cases outcome <;> rfl

theorem active_guard_gate (x : ℝ) (ps : List (Piece Bool)) (outcome : Bool) :
    Piece.active x (guardPieces (ps.filterMap fun p =>
      if p.value = outcome then some p.guards else none)) =
      (Piece.active x ps).filterMap fun v => if v = outcome then some () else none := by
  classical
  unfold guardPieces
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      by_cases hp : rootGuard p.guards x <;> by_cases ho : p.value = outcome <;>
        simp [Piece.active, hp, ho, ih]

theorem active_guard_atom (x : ℝ) (g : RootAtom) (outcome : Bool) :
    Piece.active x (guardPieces [[if outcome then g else negateAtom g]]) =
      (by classical exact if decide (g.holds x) = outcome then [()] else []) := by
  classical
  cases outcome <;> by_cases hg : g.holds x <;>
    simp [guardPieces, Piece.active, rootGuard, negateAtom_holds, hg]

/-- Guard compilation has one active conjunction for the true outcome and none for the other. -/
theorem Guard.compile_active (g : Guard) (B : ℕ) (env : List ℤ) (x : ℝ)
    (hx : 0 < x) (hB : g.FloorBound B env x) :
    ∀ outcome : Bool, Piece.active x (guardPieces (g.compile B env outcome)) =
      (by classical exact if decide (g.cont env x) = outcome then [()] else []) := by
  classical
  revert hB
  induction g with
  | affine a strict =>
      intro _ outcome
      have hc : (a.threshold env 0 strict).holds x ↔ (Guard.affine a strict).cont env x := by
        simpa only [Guard.cont, Int.cast_zero] using a.threshold_holds env 0 strict x hx
      have hh := active_guard_atom x (a.threshold env 0 strict) outcome
      rw [hc] at hh
      exact hh
  | integer a b strict =>
      rintro ⟨ha, hb⟩ outcome
      have hca := IExpr.compile_active a B env x hx ha
      have hcb := IExpr.compile_active b B env x hx hb
      cases strict <;>
        simp [Guard.compile, Guard.cont, active_guard_gate, Piece.active_pair, hca, hcb, gate_singleton]
  | and a b iha ihb =>
      rintro ⟨ha, hb⟩ outcome
      cases outcome <;> by_cases hca : a.cont env x <;> by_cases hcb : b.cont env x <;>
        simp [Guard.compile, Guard.cont, active_guard_append, active_guard_conjoin,
          iha ha, ihb hb, hca, hcb]
  | or a b iha ihb =>
      rintro ⟨ha, hb⟩ outcome
      cases outcome <;> by_cases hca : a.cont env x <;> by_cases hcb : b.cont env x <;>
        simp [Guard.compile, Guard.cont, active_guard_append, active_guard_conjoin,
          iha ha, ihb hb, hca, hcb]
  | not a iha =>
      intro ha outcome
      cases outcome <;> by_cases hca : a.cont env x <;>
        simp [Guard.compile, Guard.cont, iha ha, hca]

#print axioms Guard.compile_active

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
