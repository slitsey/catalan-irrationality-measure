module

public import CatalanCore.Uniform.Content.Generic.UR.LownerOrdinaryJointScalar
import all CatalanCore.Uniform.Content.Generic.UR.LownerOrdinaryJointScalar
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR

/-- Intrinsic rectangular shape of the shared simultaneous frame. -/
def lownerOrdinaryJointWellFormed {α : Type} (A : LownerJointFrame α) : Prop :=
  ∀ r ∈ A.rows, r.entries.length = A.columns.length

private theorem ordinaryMapM_length {α β : Type} (f : α → Option β)
    (xs : List α) (ys : List β) (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    have hh : some [] = some ys := h
    cases Option.some.inj hh
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [hx, ht] at h
      | some tail =>
        have he : y :: tail = ys := by simpa [hx, ht] using h
        subst ys
        simp only [List.length_cons, ih tail ht]

private theorem ordinaryChoosePivot_perm {α : Type} [Zero α] [DecidableEq α]
    (rows : List (LownerJointRow α)) (pivot : LownerJointRow α)
    (rest : List (LownerJointRow α)) (h : choosePivot rows = some (pivot, rest)) :
    rows.Perm (pivot :: rest) := by
  induction rows generalizing rest with
  | nil => simp [choosePivot] at h
  | cons r rows ih =>
    by_cases hz : r.entries.headD 0 = 0
    · simp only [choosePivot, if_pos hz] at h
      cases hx : choosePivot rows with
      | none => simp [hx] at h
      | some pair =>
        obtain ⟨p, rs⟩ := pair
        have he : (p, r :: rs) = (pivot, rest) := by
          exact Option.some.inj (by simpa only [hx, Option.map_some] using h)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact (List.Perm.cons r (ih rs hx)).trans (List.Perm.swap p r rs)
    · simp only [choosePivot, if_neg hz, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact List.Perm.refl _

private theorem ordinaryUpdateRow_length {α : Type} [Zero α]
    (step : α → α → α → Option α) (pivot row out : LownerJointRow α)
    (h : updateJointRow step pivot row = some out) :
    out.entries.length = min row.entries.tail.length pivot.entries.tail.length := by
  simp only [updateJointRow, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨load, _, entries, he, rfl⟩ := h
  simpa only [List.length_zip] using ordinaryMapM_length _ _ entries he

private theorem ordinaryUpdateFrame_shape {α : Type} [Zero α]
    (step : α → α → α → Option α) (c : α × α) (cs : List (α × α))
    (pivot : LownerJointRow α) (rest : List (LownerJointRow α)) (out : LownerJointFrame α)
    (hp : pivot.entries.length = cs.length + 1)
    (hr : ∀ r ∈ rest, r.entries.length = cs.length + 1)
    (h : updateFrame step c cs pivot rest = some out) :
    out.columns.length = cs.length ∧ out.rows.length = rest.length ∧
      lownerOrdinaryJointWellFormed out := by
  simp only [updateFrame, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨columns, hc, rows, hs, rfl⟩ := h
  have hcl : columns.length = cs.length := by
    have hlen := ordinaryMapM_length _ _ columns hc
    simpa only [List.length_zip, List.length_tail, hp, Nat.add_sub_cancel, min_self] using hlen
  have hrl := ordinaryMapM_length _ _ rows hs
  refine ⟨hcl, hrl, ?_⟩
  intro r hout
  have memOutput {xs : List (LownerJointRow α)} {ys : List (LownerJointRow α)}
      (hm : xs.mapM (updateJointRow step pivot) = some ys) :
      ∀ y ∈ ys, ∃ x ∈ xs, updateJointRow step pivot x = some y := by
    induction xs generalizing ys with
    | nil =>
      have he : some [] = some ys := hm
      cases Option.some.inj he
      simp
    | cons x xs ih =>
      rw [List.mapM_cons] at hm
      cases hx : updateJointRow step pivot x with
      | none => simp [hx] at hm
      | some y =>
        cases ht : xs.mapM (updateJointRow step pivot) with
        | none => simp [hx, ht] at hm
        | some tail =>
          have he : y :: tail = ys := by simpa [hx, ht] using hm
          subst ys
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨x, List.mem_cons_self, hx⟩
          · obtain ⟨a, ha, he⟩ := ih ht z hz
            exact ⟨a, List.mem_cons_of_mem _ ha, he⟩
  obtain ⟨source, hsource, hstep⟩ := memOutput hs r hout
  rw [ordinaryUpdateRow_length step pivot source r hstep, List.length_tail,
    List.length_tail, hp, hr source hsource, Nat.add_sub_cancel, min_self, hcl]

/-- The enriched recurrence's two moment-list lengths count exactly the free
    coordinates on each side. It preserves every failure branch of the source. -/
theorem lownerOrdinaryJointTrace_dimensions {α β : Type} [Zero α] [DecidableEq α]
    (step : α → α → α → α → α → Option α) (emit : α → (α × α) → β)
    (fuel : ℕ) (q : α) (A : LownerJointFrame α)
    (out : LownerOrdinaryJointTrace α β) (hA : lownerOrdinaryJointWellFormed A)
    (h : lownerOrdinaryJointTrace step emit fuel q A = some out) :
    out.moments.1.length + out.pivots.length = A.columns.length ∧
      out.moments.2.length + out.pivots.length = A.rows.length := by
  induction fuel generalizing q A out with
  | zero =>
    simp only [lownerOrdinaryJointTrace] at h
    split at h
    · rename_i hc
      have he : A.columns = [] := List.isEmpty_iff.mp hc
      cases Option.some.inj h
      simp [he]
    · cases h
  | succ n ih =>
    cases hc : A.columns with
    | nil =>
      simp only [lownerOrdinaryJointTrace, hc, Option.some.injEq] at h
      subst out
      simp [hc]
    | cons c cs =>
      have shape (r : LownerJointRow α) (hr : r ∈ A.rows) :
          r.entries.length = cs.length + 1 := by simpa only [hc, List.length_cons] using hA r hr
      cases hp : choosePivot A.rows with
      | none =>
        have hs : ∃ next, lownerOrdinaryJointTrace step emit n q
            ⟨cs, dropFirstColumn A.rows⟩ = some next ∧
            { next with moments := (emit q c :: next.moments.1, next.moments.2) } = out := by
          simpa only [lownerOrdinaryJointTrace, hc, hp, Option.map_eq_some_iff] using h
        obtain ⟨next, hn, rfl⟩ := hs
        have hnext : lownerOrdinaryJointWellFormed (⟨cs, dropFirstColumn A.rows⟩ : LownerJointFrame α) := by
          intro r hr
          obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hr
          simpa only [List.length_tail, shape source hs, Nat.add_sub_cancel]
        have hi := ih q ⟨cs, dropFirstColumn A.rows⟩ next hnext hn
        simp only [dropFirstColumn, List.length_map] at hi
        simpa only [List.length_cons, dropFirstColumn, List.length_map, hc] using
          (show next.moments.1.length + 1 + next.pivots.length = cs.length + 1 ∧
            next.moments.2.length + next.pivots.length = A.rows.length from by omega)
      | some pair =>
        obtain ⟨pivot, rest⟩ := pair
        have perm := ordinaryChoosePivot_perm A.rows pivot rest hp
        have hpMem : pivot ∈ A.rows := perm.mem_iff.mpr (List.mem_cons_self)
        have hrMem : ∀ r ∈ rest, r ∈ A.rows :=
          fun r hr => perm.mem_iff.mpr (List.mem_cons_of_mem _ hr)
        have hs : ∃ nextFrame next,
            updateFrame (step q (pivot.entries.headD 0)) c cs pivot rest = some nextFrame ∧
            lownerOrdinaryJointTrace step emit n (pivot.entries.headD 0) nextFrame = some next ∧
            { next with pivots := ⟨q, pivot.entries.headD 0, c, pivot.load⟩ :: next.pivots } = out := by
          simpa only [lownerOrdinaryJointTrace, hc, hp, Option.bind_eq_some_iff,
            Option.map_eq_some_iff, exists_and_left] using h
        obtain ⟨nextFrame, next, hu, hn, rfl⟩ := hs
        obtain ⟨hcols, hrows, hwf⟩ := ordinaryUpdateFrame_shape _ c cs pivot rest nextFrame
          (shape pivot hpMem) (fun r hr => shape r (hrMem r hr)) hu
        have hi := ih _ nextFrame next hwf hn
        have hlen := perm.length_eq
        simp only [List.length_cons] at hlen ⊢
        omega

#print axioms lownerOrdinaryJointTrace_dimensions
end CatalanCore.Uniform.Content.Generic.UR




