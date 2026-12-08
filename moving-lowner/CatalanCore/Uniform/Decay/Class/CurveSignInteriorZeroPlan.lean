module

public import CatalanCore.Uniform.Decay.Class.CurveSignInteriorZeroReading

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Metric Set

/-- A finite isolating disc in one named normalized coordinate. The
multiplicity is that of the phase in that coordinate. -/
structure InteriorZeroRow where
  chart : Nat
  realCentre : ℚ
  imagCentre : ℚ
  radius : ℚ
  phaseOrder : Nat

noncomputable def InteriorZeroRow.centre (row : InteriorZeroRow) : ℂ :=
  ⟨row.realCentre, row.imagCentre⟩

noncomputable def InteriorZeroRow.points {X : Type*} [TopologicalSpace X] (row : InteriorZeroRow)
    (curve : SolvedMarkedCurve X) : Set X :=
  {x ∈ curve.phaseZeros | ∃ i : Fin curve.chartCount, i.val = row.chart ∧
    x ∈ (curve.chart i).coordinate.source ∧
    (curve.chart i).coordinate x ∈ closedBall row.centre (row.radius : ℝ)}

noncomputable def InteriorZeroRow.mark {X : Type*} [TopologicalSpace X] (row : InteriorZeroRow)
    (curve : SolvedMarkedCurve X) : Option (InteriorZeroMark X) := by
  classical
  exact if isolated : ∃! x, x ∈ row.points curve then
    some ⟨Classical.choose isolated.exists, row.phaseOrder⟩ else none

theorem InteriorZeroRow.mark_sound {X : Type*} [TopologicalSpace X] {row : InteriorZeroRow}
    {curve : SolvedMarkedCurve X} {mark : InteriorZeroMark X} (read : row.mark curve = some mark) :
    mark.point ∈ row.points curve ∧ mark.phaseOrder = row.phaseOrder := by
  classical
  by_cases isolated : ∃! x, x ∈ row.points curve
  · rw [InteriorZeroRow.mark, dif_pos isolated] at read
    cases read
    exact ⟨Classical.choose_spec isolated.exists, rfl⟩
  · simp [InteriorZeroRow.mark, isolated] at read

theorem InteriorZeroRow.exists_mark {X : Type*} [TopologicalSpace X] {row : InteriorZeroRow}
    {curve : SolvedMarkedCurve X} (isolated : ∃! x, x ∈ row.points curve) :
    ∃ mark, row.mark curve = some mark := by
  classical
  rw [InteriorZeroRow.mark, dif_pos isolated]
  exact ⟨_, rfl⟩

inductive InteriorZeroMethod
  | algebraic
  | winding (total : Nat)

structure InteriorZeroPlan where
  rows : List InteriorZeroRow
  method : InteriorZeroMethod

noncomputable def InteriorZeroPlan.marks {X : Type*} [TopologicalSpace X]
    (plan : InteriorZeroPlan) (curve : SolvedMarkedCurve X) : List (InteriorZeroMark X) :=
  plan.rows.filterMap (fun row => row.mark curve)

/-- Local isolation, order, and disjointness of the finite normalized marks.
The bank or winding calculation supplies their global exhaustion. -/
structure InteriorZeroPlan.LocalBinding {X : Type*} [TopologicalSpace X]
    (plan : InteriorZeroPlan) (curve : SolvedMarkedCurve X) : Prop where
  isolated : ∀ row ∈ plan.rows, ∃! x, x ∈ row.points curve
  separated : plan.rows.Pairwise (fun a b => Disjoint (a.points curve) (b.points curve))
  orders : ∀ row ∈ plan.rows, ∀ x ∈ row.points curve, curve.phaseOrder x = row.phaseOrder

private theorem marks_nodup_of_disjoint {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (rows : List InteriorZeroRow)
    (separated : rows.Pairwise (fun a b => Disjoint (a.points curve) (b.points curve))) :
    ((rows.filterMap (fun row => row.mark curve)).map (fun mark => mark.point)).Nodup := by
  induction rows with
  | nil => simp
  | cons row tail ih =>
    have distinct := List.pairwise_cons.mp separated
    rw [List.filterMap_cons]
    cases eq : row.mark curve with
    | none => exact ih distinct.2
    | some mark =>
      apply List.nodup_cons.mpr
      refine ⟨?_, ih distinct.2⟩
      intro duplicated
      obtain ⟨other, hOther, samePoint⟩ := List.mem_map.mp duplicated
      obtain ⟨r, hr, hrMark⟩ := List.mem_filterMap.mp hOther
      have atR : other.point ∈ r.points curve := (InteriorZeroRow.mark_sound hrMark).1
      change other.point = mark.point at samePoint
      exact Set.disjoint_left.mp (distinct.1 r hr) (InteriorZeroRow.mark_sound eq).1 (samePoint ▸ atR)

theorem InteriorZeroPlan.LocalBinding.marks_sound {X : Type*} [TopologicalSpace X]
    {plan : InteriorZeroPlan} {curve : SolvedMarkedCurve X} (binding : plan.LocalBinding curve) :
    ((plan.marks curve).map (fun mark => mark.point)).Nodup ∧
      ∀ mark ∈ plan.marks curve, mark.point ∈ curve.phaseZeros ∧
        curve.phaseOrder mark.point = mark.phaseOrder := by
  refine ⟨marks_nodup_of_disjoint curve plan.rows binding.separated, ?_⟩
  intro mark hm
  obtain ⟨row, hr, read⟩ := List.mem_filterMap.mp hm
  have spec := InteriorZeroRow.mark_sound read
  exact ⟨spec.1.1, (binding.orders row hr mark.point spec.1).trans spec.2.symm⟩

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.InteriorZeroPlan.LocalBinding.marks_sound
