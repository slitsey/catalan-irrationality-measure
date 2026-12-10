module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityCompileBounds

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

theorem rootGuard_append_iff (as bs : List RootAtom) (x : ℝ) :
    rootGuard (as ++ bs) x ↔ rootGuard as x ∧ rootGuard bs x := by
  constructor
  · intro h
    exact ⟨fun g hg => h g (List.mem_append.mpr (Or.inl hg)),
      fun g hg => h g (List.mem_append.mpr (Or.inr hg))⟩
  · rintro ⟨ha, hb⟩ g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact ha g hg
    · exact hb g hg

theorem negateAtom_holds (g : RootAtom) (x : ℝ) :
    (negateAtom g).holds x ↔ ¬g.holds x := by
  rcases g with ⟨s, a, strict⟩
  cases strict <;> simp [negateAtom, RootAtom.holds] <;>
    constructor <;> intro h <;> linarith

theorem mem_indices_iff (lo hi k : ℤ) :
    k ∈ GExpr.indices lo hi ↔ lo ≤ k ∧ k ≤ hi := by
  simp only [GExpr.indices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi', rfl⟩
    omega
  · rintro ⟨hl, hh⟩
    refine ⟨(k - lo).toNat, ?_, ?_⟩ <;> omega

theorem indices_nodup (lo hi : ℤ) : (GExpr.indices lo hi).Nodup := by
  unfold GExpr.indices
  apply List.Nodup.map (f := fun i : ℕ => lo + (i : ℤ))
  · intro i j hij
    change lo + (i : ℤ) = lo + (j : ℤ) at hij
    have hcast : (i : ℤ) = (j : ℤ) := add_left_cancel hij
    exact_mod_cast hcast
  · exact List.nodup_range

theorem Affine.threshold_value (a : Affine) (env : List ℤ) (k : ℤ)
    (strict : Bool) (x : ℝ) (hx : 0 < x) :
    ((a.threshold env k strict).slope : ℝ) * x + (a.threshold env k strict).intercept =
      match a.coord with
      | .physical => a.cont env x - k
      | .reciprocal => x * (a.cont env x - k) := by
  have hxne : x ≠ 0 := hx.ne'
  cases hc : a.coord
  · simp [Affine.threshold, Affine.cont, hc]
    <;> ring
  · simp [Affine.threshold, Affine.cont, hc]
    field_simp
    <;> ring

theorem Affine.threshold_holds (a : Affine) (env : List ℤ) (k : ℤ)
    (strict : Bool) (x : ℝ) (hx : 0 < x) :
    (a.threshold env k strict).holds x ↔
      if strict then (k : ℝ) < a.cont env x else (k : ℝ) ≤ a.cont env x := by
  have ht : (a.threshold env k strict).strict = strict := by
    cases hc : a.coord <;> simp [Affine.threshold, hc]
  simp only [RootAtom.holds, ht]
  simp only [a.threshold_value env k strict x hx]
  cases hc : a.coord
  · simp only [hc]
    cases strict
    · exact sub_nonneg
    · exact sub_pos
  · simp only [hc]
    cases strict
    · exact (mul_nonneg_iff_of_pos_left hx).trans sub_nonneg
    · exact (mul_pos_iff_of_pos_left hx).trans sub_pos

theorem floorBranch_holds (a : Affine) (env : List ℤ) (k : ℤ) (x : ℝ) (hx : 0 < x) :
    rootGuard [a.threshold env k false, negateAtom (a.threshold env (k + 1) false)] x ↔
      ⌊a.cont env x⌋ = k := by
  simp [rootGuard, negateAtom_holds, Affine.threshold_holds, hx, Int.floor_eq_iff]

namespace Piece

/-- All active branch values, retaining multiplicity for the sum-density semantics. -/
noncomputable def active {α : Type} (x : ℝ) : List (Piece α) → List α
  | [] => []
  | p :: ps => by
      classical
      exact if rootGuard p.guards x then p.value :: active x ps else active x ps

theorem active_append {α : Type} (x : ℝ) (as bs : List (Piece α)) :
    active x (as ++ bs) = active x as ++ active x bs := by
  classical
  induction as with
  | nil => rfl
  | cons a as ih =>
      by_cases ha : rootGuard a.guards x <;> simp [active, ha, ih]

theorem active_map {α β : Type} (x : ℝ) (f : α → β) (ps : List (Piece α)) :
    active x (ps.map (Piece.map f)) = (active x ps).map f := by
  classical
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      by_cases hp : rootGuard p.guards x <;> simp [active, Piece.map, hp, ih]

theorem active_prefix {α β : Type} (x : ℝ) (gs : List RootAtom) (f : α → β)
    (ps : List (Piece α)) :
    active x (ps.map fun p => (⟨gs ++ p.guards, f p.value⟩ : Piece β)) =
      (by classical exact if rootGuard gs x then (active x ps).map f else []) := by
  classical
  induction ps with
  | nil => simp [active]
  | cons p ps ih =>
      by_cases hg : rootGuard gs x <;> by_cases hp : rootGuard p.guards x <;>
        simp [active, rootGuard_append_iff, hg, hp, ih]

theorem active_pair {α β γ : Type} (x : ℝ) (f : α → β → γ)
    (as : List (Piece α)) (bs : List (Piece β)) :
    active x (Piece.pair f as bs) =
      (active x as).flatMap fun a => (active x bs).map (f a) := by
  classical
  induction as with
  | nil => rfl
  | cons a as ih =>
      change active x ((bs.map fun b => ⟨a.guards ++ b.guards, f a.value b.value⟩) ++
        Piece.pair f as bs) = _
      rw [active_append, active_prefix, ih]
      by_cases ha : rootGuard a.guards x <;> simp [active, ha]

theorem active_none {α : Type} (x : ℝ) (xs : List α) (f : α → Piece α)
    (h : ∀ i ∈ xs, ¬rootGuard (f i).guards x) : active x (xs.map f) = [] := by
  classical
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      have hi := h i (by simp)
      have hxs := ih (fun j hj => h j (by simp [hj]))
      simp [active, hi, hxs]

theorem active_select {α : Type} (x : ℝ) (xs : List α) (z : α) (f : α → Piece α)
    (hv : ∀ i, (f i).value = i)
    (hg : ∀ i, rootGuard (f i).guards x ↔ i = z)
    (hn : xs.Nodup) (hz : z ∈ xs) : active x (xs.map f) = [z] := by
  classical
  induction xs with
  | nil => simp at hz
  | cons i xs ih =>
      obtain ⟨hin, hnd⟩ := List.nodup_cons.mp hn
      by_cases hi : i = z
      · subst i
        have hhead := (hg z).mpr rfl
        have hrest : active x (xs.map f) = [] := by
          apply active_none
          intro j hj hjg
          have hjz := (hg j).mp hjg
          subst j
          exact hin hj
        simp [active, hhead, hv, hrest]
      · have hhead : ¬rootGuard (f i).guards x := fun h => hi ((hg i).mp h)
        have hzx : z ∈ xs := by
          rcases List.mem_cons.mp hz with hzi | hz'
          · exact False.elim (hi hzi.symm)
          · exact hz'
        have hrest := ih hnd hzx
        simp [active, hhead, hrest]

end Piece

theorem floorPieces_active (B : ℕ) (env : List ℤ) (a : Affine) (x : ℝ)
    (hx : 0 < x) (hB : -(B : ℤ) ≤ ⌊a.cont env x⌋ ∧ ⌊a.cont env x⌋ ≤ B) :
    Piece.active x (floorPieces B env a) = [⌊a.cont env x⌋] := by
  apply Piece.active_select x (GExpr.indices (-(B : ℤ)) B) ⌊a.cont env x⌋
    (fun k => ⟨[a.threshold env k false, negateAtom (a.threshold env (k + 1) false)], k⟩)
  · intro k
    rfl
  · intro k
    exact (floorBranch_holds a env k x hx).trans eq_comm
  · exact indices_nodup _ _
  · exact (mem_indices_iff _ _ _).mpr hB

#print axioms floorPieces_active
#print axioms Piece.active_select
#print axioms Piece.active_pair
#print axioms negateAtom_holds

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
