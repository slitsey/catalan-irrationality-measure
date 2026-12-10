module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityPartition

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

namespace Piece

/-- Substitute a branch-dependent compiler, retaining the outer guard conjunction. -/
def bind {α β : Type} (ps : List (Piece α)) (f : α → List (Piece β)) : List (Piece β) :=
  ps.flatMap fun p => (f p.value).map fun q => ⟨p.guards ++ q.guards, q.value⟩

theorem active_bind {α β : Type} (x : ℝ) (ps : List (Piece α)) (f : α → List (Piece β)) :
    active x (bind ps f) = (active x ps).flatMap fun a => active x (f a) := by
  classical
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      change active x (((f p.value).map fun q => ⟨p.guards ++ q.guards, q.value⟩) ++
        bind ps f) = _
      rw [active_append, active_prefix (f := fun b : β => b), ih]
      by_cases hp : rootGuard p.guards x <;> simp [active, hp]

end Piece

def guardPieces (gs : List (List RootAtom)) : List (Piece Unit) :=
  gs.map fun g => ⟨g, ()⟩

theorem guardPieces_conjoin (as bs : List (List RootAtom)) :
    guardPieces (as.flatMap fun ga => bs.map (ga ++ ·)) =
      Piece.bind (guardPieces as) (fun _ => guardPieces bs) := by
  simp [guardPieces, Piece.bind, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def]

theorem attachGuards_bind (gs : List (List RootAtom)) (ps : List (Piece Form)) :
    attachGuards gs ps = Piece.bind (guardPieces gs) (fun _ => ps) := by
  simp [attachGuards, guardPieces, Piece.bind, List.flatMap_map]

theorem active_guard_conjoin (x : ℝ) (as bs : List (List RootAtom)) :
    Piece.active x (guardPieces (as.flatMap fun ga => bs.map (ga ++ ·))) =
      (Piece.active x (guardPieces as)).flatMap fun _ => Piece.active x (guardPieces bs) := by
  rw [guardPieces_conjoin, Piece.active_bind]

theorem active_attachGuards (x : ℝ) (gs : List (List RootAtom)) (ps : List (Piece Form)) :
    Piece.active x (attachGuards gs ps) =
      (Piece.active x (guardPieces gs)).flatMap fun _ => Piece.active x ps := by
  rw [attachGuards_bind, Piece.active_bind]

/-- The two nested substitutions expose the unique active pair of candidate payloads. -/
theorem extremumPieces_bind (isMin : Bool) (as bs : List (Piece Form)) :
    extremumPieces isMin as bs = Piece.bind as (fun a => Piece.bind bs (fun b =>
      let delta : RootAtom := if isMin then ⟨b.v - a.v, b.u - a.u, false⟩
        else ⟨a.v - b.v, a.u - b.u, false⟩
      [⟨[delta], a⟩, ⟨[negateAtom delta], b⟩])) := by
  simp [extremumPieces, Piece.bind, List.map_flatMap, List.map_map, List.append_assoc,
    Function.comp_def]

#print axioms Piece.active_bind

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
