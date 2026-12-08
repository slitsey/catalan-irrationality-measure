module

public import CatalanCore.Uniform.Decay.Class.CurveSignPairingChecker

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Set

def PairingSector.carrier {X : Type*} (sector : PairingSector) (piece : Nat → Set X) : Set X :=
  ⋃ j ∈ {j | j ∈ sector.pieces.toList}, piece j

/-- The computed piece lists are exactly the distinct connected strict
sectors, with the declared sign on the whole carrier of each row. -/
def PairingPlan.SectorsCorrect {X : Type*} [TopologicalSpace X]
    (p : PairingPlan) (curve : SolvedMarkedCurve X) : Prop :=
  ∃ piece : Nat → Set X,
    (∀ row ∈ p.sectors.toList, ∃ x ∈ curve.nonzeroRegion,
      row.carrier piece = connectedComponentIn curve.nonzeroRegion x ∧
        ∀ y ∈ row.carrier piece, row.sign.Holds (curve.u y)) ∧
    (∀ x ∈ curve.nonzeroRegion, ∃ row ∈ p.sectors.toList, x ∈ row.carrier piece) ∧
    (p.sectors.toList.map (fun row => row.carrier piece)).Nodup

/-- Geometric interpretation of the indexed open pieces and their overlap
rows. Scalar seeds carry only their actual point values. -/
structure PairingSectorBinding {X : Type*} [TopologicalSpace X]
    (d : PairingData) (curve : SolvedMarkedCurve X) (value : Nat → ℝ) where
  piece : Fin d.pieceCount → Set X
  cover : (⋃ j, piece j) = curve.nonzeroRegion
  openPiece : ∀ j, IsOpen (piece j)
  connectedPiece : ∀ j, IsPreconnected (piece j)
  adjacent : ∀ j k, d.overlapGraph.Adj j k ↔ j ≠ k ∧ (piece j ∩ piece k).Nonempty
  points : ∀ seed ∈ d.sectorSeeds, ∃ x ∈ piece seed.piece, curve.u x = value seed.scalar

theorem checkPairing_sectors_sound {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (d : PairingData)
    (orders : LocalOrderData) (values : BoundaryValueData) (value : Nat → ℝ)
    (bound : PairingSectorBinding d curve value) (hvalues : values.Correct value)
    (zero : value orders.zero = 0) (accepted : checkPairing orders values d = true) :
    (pairingPlan d).SectorsCorrect curve := by
  let piece (j : ℕ) := if hj : j < d.pieceCount then bound.piece ⟨j, hj⟩ else ∅
  let row (seed : PairingSectorSeed d.pieceCount) : PairingSector :=
    ⟨seed.toSectorSeed.pieces d.overlapGraph, seed.sign⟩
  have rows : (pairingPlan d).sectors.toList = d.sectorSeeds.map row := rfl
  have checks := accepted
  simp only [checkPairing, Bool.and_eq_true] at checks
  have read (seed : PairingSectorSeed d.pieceCount) (hs : seed ∈ d.sectorSeeds) :
      seed.toSectorSeed.readSign values orders.zero = some seed.sign :=
    of_decide_eq_true (List.all_eq_true.mp checks.2.2 seed hs)
  have pieceSubset (i : Fin d.pieceCount) : bound.piece i ⊆ curve.nonzeroRegion :=
    bound.cover ▸ subset_iUnion bound.piece i
  have realSect (seed : PairingSectorSeed d.pieceCount) (hs : seed ∈ d.sectorSeeds) :
      (row seed).carrier piece = overlapSector d.overlapGraph bound.piece seed.piece ∧
      ∀ y ∈ (row seed).carrier piece, seed.sign.Holds (curve.u y) := by
    obtain ⟨x, hx, atX⟩ := bound.points seed hs
    have produced : seed.toSectorSeed.plan d.overlapGraph values orders.zero = some (row seed) := by
      simp only [SectorSeed.plan, read seed hs, Option.map_some, row]
    have spec := curve.sector_seed_plan_sound d.overlapGraph bound.piece bound.cover bound.openPiece
      bound.connectedPiece bound.adjacent seed.toSectorSeed hvalues zero hx atX produced
    have sameCarrier : (row seed).carrier piece = overlapSector d.overlapGraph bound.piece seed.piece := by
      ext y
      simp only [PairingSector.carrier, overlapSector, mem_iUnion, mem_setOf_eq]
      constructor
      · rintro ⟨j, hj, hy⟩
        by_cases inRange : j < d.pieceCount
        · have onPiece : y ∈ bound.piece ⟨j, inRange⟩ := by simpa only [piece, dif_pos inRange] using hy
          exact ⟨⟨j, inRange⟩, (spec.1 ⟨j, inRange⟩).mp hj, onPiece⟩
        · simp only [piece, dif_neg inRange, mem_empty_iff_false] at hy
      · rintro ⟨i, hi, hy⟩
        exact ⟨i.val, (spec.1 i).mpr hi, by simpa only [piece, dif_pos i.isLt] using hy⟩
    refine ⟨sameCarrier, ?_⟩
    rw [sameCarrier, overlapSector_eq_connectedComponentIn d.overlapGraph bound.piece bound.cover
      bound.openPiece bound.connectedPiece bound.adjacent seed.piece hx]
    exact spec.2
  refine ⟨piece, ?_, ?_, ?_⟩
  · rw [rows]
    intro sector hs
    obtain ⟨seed, inSeeds, rfl⟩ := List.mem_map.mp hs
    obtain ⟨x, hx, _⟩ := bound.points seed inSeeds
    refine ⟨x, pieceSubset _ hx, ?_, (realSect seed inSeeds).2⟩
    rw [(realSect seed inSeeds).1]
    exact overlapSector_eq_connectedComponentIn d.overlapGraph bound.piece bound.cover bound.openPiece
      bound.connectedPiece bound.adjacent seed.piece hx
  · intro x hx
    have existsPiece : x ∈ ⋃ j, bound.piece j := bound.cover.symm ▸ hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp existsPiece
    obtain ⟨seed, hs, reach, _⟩ := checkPairing_sector_covered accepted i
    refine ⟨row seed, rows.symm ▸ List.mem_map.mpr ⟨seed, hs, rfl⟩, ?_⟩
    rw [(realSect seed hs).1]
    exact mem_iUnion₂.mpr ⟨i, reach.symm, hi⟩
  · have sectorCheck := checks.2.1
    simp only [checkSectorSeeds, Bool.and_eq_true, decide_eq_true_eq] at sectorCheck
    have different := sectorCheck.2.1
    rw [List.map_map] at different
    rw [rows, List.map_map]
    change List.Pairwise _ _ at different ⊢
    rw [List.pairwise_map] at different ⊢
    apply List.Pairwise.imp_of_mem _ different
    intro left right hl hr notSame sameCarrier
    obtain ⟨x, hx, _⟩ := bound.points left hl
    have xLeft : x ∈ (row left).carrier piece := by
      rw [(realSect left hl).1]
      exact mem_iUnion₂.mpr ⟨left.piece, SimpleGraph.Reachable.refl _, hx⟩
    change (row left).carrier piece = (row right).carrier piece at sameCarrier
    have xRight : x ∈ overlapSector d.overlapGraph bound.piece right.piece := by
      rw [← (realSect right hr).1, ← sameCarrier]
      exact xLeft
    obtain ⟨i, reach, hi⟩ := mem_iUnion₂.mp xRight
    have connect : d.overlapGraph.Reachable left.piece right.piece := by
      by_cases eq : i = left.piece
      · simpa only [eq] using reach.symm
      · exact (((bound.adjacent i left.piece).mpr ⟨eq, ⟨x, hi, hx⟩⟩).reachable.symm).trans reach.symm
    exact notSame ((componentRepresentative_eq_iff d.overlapGraph).mpr connect)

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.checkPairing_sectors_sound
