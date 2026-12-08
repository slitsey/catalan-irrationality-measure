module

public import CatalanCore.Uniform.Decay.Class.CurveSignPhaseCover
public import CatalanCore.Uniform.Decay.Class.CurveSignPhaseCompact

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Set
open scoped BigOperators

structure InteriorZeroMark (X : Type*) where
  point : X
  phaseOrder : ℕ

/-- The actual normalized interior phase zeros, with their local phase
multiplicities. The differential order is read separately at graph vertices. -/
structure InteriorZeroReading {Surface : Type*} (X : Set Surface)
    (F : Surface → ℂ) (phaseOrder : Surface → ℕ)
    (marks : List (InteriorZeroMark Surface)) : Prop where
  noDuplicates : (marks.map (fun m => m.point)).Nodup
  allInterior : ∀ m ∈ marks, m.point ∈ X
  zeros : ∀ x ∈ X, F x = 0 ↔ ∃ m ∈ marks, x = m.point
  orders : ∀ m ∈ marks, phaseOrder m.point = m.phaseOrder

theorem SolvedMarkedCurve.phaseZeroReading_of_set_eq {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (marks : List (InteriorZeroMark X))
    (distinct : (marks.map (fun mark => mark.point)).Nodup)
    (readout : curve.phaseZeros = {x | ∃ mark ∈ marks, x = mark.point})
    (orders : ∀ mark ∈ marks, curve.phaseOrder mark.point = mark.phaseOrder) :
    InteriorZeroReading curve.interior curve.phase curve.phaseOrder marks := by
  refine ⟨distinct, ?_, ?_, orders⟩
  · intro mark hm
    exact (show mark.point ∈ curve.phaseZeros from readout.symm ▸ ⟨mark, hm, rfl⟩).1
  · intro x hx
    change curve.phase x = 0 ↔ x ∈ {x | ∃ mark ∈ marks, x = mark.point}
    rw [← readout]
    exact ⟨fun zero => ⟨hx, zero⟩, fun zero => zero.2⟩

/-- Candidate exhaustion on each actual marked bank and its exceptional
points produces the normalized phase-zero list. -/
theorem SolvedMarkedCurve.phaseZeroReading_of_marked_banks
    {X : Type*} [TopologicalSpace X] (curve : SolvedMarkedCurve X) {nb ne : ℕ}
    (bank : Fin nb → Set X) (exceptional : Fin ne → X)
    (bankInterior : ∀ i, bank i ⊆ curve.interior)
    (exceptionalInterior : ∀ i, exceptional i ∈ curve.interior)
    (cover : ∀ x ∈ curve.interior, (∃ i, x ∈ bank i) ∨ ∃ j, x = exceptional j)
    (entries : Fin nb → Set X) (finite : ∀ i, (entries i).Finite)
    (bankReading : ∀ i, {x ∈ bank i | curve.phase x = 0} = entries i)
    (keep : Fin ne → Bool) (exceptionalReading : ∀ j, keep j = true ↔ curve.phase (exceptional j) = 0)
    (marks : List (InteriorZeroMark X))
    (distinct : (marks.map (fun mark => mark.point)).Nodup)
    (listed : {x | ∃ mark ∈ marks, x = mark.point} =
      (⋃ i, entries i) ∪ {x | ∃ j, x = exceptional j ∧ keep j = true})
    (orders : ∀ mark ∈ marks, curve.phaseOrder mark.point = mark.phaseOrder) :
    InteriorZeroReading curve.interior curve.phase curve.phaseOrder marks :=
  curve.phaseZeroReading_of_set_eq marks distinct
    ((phaseZeros_of_marked_cover curve bank exceptional bankInterior exceptionalInterior cover
      entries finite bankReading keep exceptionalReading).1.trans listed.symm)
    orders

/-- A winding whose exact total multiplicities the listed local multiplicities
exhausts the normalized interior zeros. Positivity excludes every missed
zero after the compact marked truncation. -/
theorem SolvedMarkedCurve.phaseZeroReading_of_winding_total
    {X : Type*} [TopologicalSpace X] [DecidableEq X] (curve : SolvedMarkedCurve X) {K : Set X}
    (compact : IsCompact K) (internal : K ⊆ curve.interior) (truncation : curve.phaseZeros ⊆ K)
    (marks : List (InteriorZeroMark X)) (distinct : (marks.map (fun mark => mark.point)).Nodup)
    (genuine : ∀ mark ∈ marks, mark.point ∈ curve.phaseZeros)
    (orders : ∀ mark ∈ marks, curve.phaseOrder mark.point = mark.phaseOrder)
    (winding : ℕ) (multiplicities : (marks.map (fun mark => mark.phaseOrder)).sum = winding)
    (argumentPrinciple : winding = ∑ v ∈ (curve.finite_phaseZeros_in_compact compact internal).toFinset,
      curve.phaseOrder v) :
    InteriorZeroReading curve.interior curve.phase curve.phaseOrder marks := by
  let points := marks.map (fun mark => mark.point)
  let names := points.toFinset
  have zeros : ∀ v ∈ names, v ∈ curve.phaseZeros := by
    intro v hv
    have hp : v ∈ points := List.mem_toFinset.mp hv
    obtain ⟨mark, hm, rfl⟩ := List.mem_map.mp hp
    exact genuine mark hm
  have namedOrders : (∑ v ∈ names, curve.phaseOrder v) = (marks.map (fun mark => mark.phaseOrder)).sum := by
    rw [List.sum_toFinset curve.phaseOrder distinct]
    rw [List.map_map]
    congr 1
    exact List.map_congr_left (fun mark hm => orders mark hm)
  have exact := curve.phaseZeros_eq_of_winding_order_sum compact internal truncation names zeros
    (namedOrders.trans (multiplicities.trans argumentPrinciple))
  refine curve.phaseZeroReading_of_set_eq marks distinct (exact.trans ?_) orders
  ext v
  simp only [Finset.mem_coe, names, points, List.mem_toFinset, List.mem_map, mem_setOf_eq]
  constructor
  · rintro ⟨mark, hm, h⟩
    exact ⟨mark, hm, h.symm⟩
  · rintro ⟨mark, hm, h⟩
    exact ⟨mark, hm, h.symm⟩

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.phaseZeroReading_of_winding_total
