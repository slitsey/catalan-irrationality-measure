module

public import CatalanCore.Uniform.Decay.Class.CurveSignCutFace
public import CatalanCore.Uniform.Decay.Class.CurveSignPairingVertical
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Set

/-- The sector assembled from the local pieces in one overlap-graph class. -/
def overlapSector {X I : Type*} (G : SimpleGraph I) (piece : I → Set X) (i : I) : Set X :=
  ⋃ j ∈ {j | G.Reachable i j}, piece j

/-- Local open connected pieces joined by their exact overlaps recover the
whole component of the nonzero region containing the marked seed. -/
theorem overlapSector_eq_connectedComponentIn {X I : Type*} [TopologicalSpace X]
    (G : SimpleGraph I) (piece : I → Set X) {region : Set X}
    (cover : (⋃ j, piece j) = region) (openPiece : ∀ j, IsOpen (piece j))
    (connectedPiece : ∀ j, IsPreconnected (piece j))
    (adjacent : ∀ j k, G.Adj j k ↔ j ≠ k ∧ (piece j ∩ piece k).Nonempty)
    (i : I) {x : X} (seed : x ∈ piece i) :
    overlapSector G piece i = connectedComponentIn region x := by
  let same := {j : I | G.Reachable i j}
  let inside := ⋃ j ∈ same, piece j
  let outside := ⋃ j ∈ sameᶜ, piece j
  have seedIn : x ∈ inside := mem_iUnion₂.mpr ⟨i, SimpleGraph.Reachable.refl i, seed⟩
  have pieceIn (j : I) : piece j ⊆ region := cover ▸ subset_iUnion piece j
  have subset : inside ⊆ region := by
    intro z hz
    obtain ⟨j, _, inPiece⟩ := mem_iUnion₂.mp hz
    exact pieceIn j inPiece
  have openInside : IsOpen inside := isOpen_iUnion (fun j => isOpen_iUnion (fun _ => openPiece j))
  have openOutside : IsOpen outside := isOpen_iUnion (fun j => isOpen_iUnion (fun _ => openPiece j))
  have all : region ⊆ inside ∪ outside := by
    intro z hz
    rw [← cover] at hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    by_cases reaches : j ∈ same
    · exact Or.inl (mem_iUnion₂.mpr ⟨j, reaches, hj⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, reaches, hj⟩)
  have disjoint : Disjoint inside outside := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨j, reachJ, hj⟩ := mem_iUnion₂.mp hz
    obtain ⟨k, notReachK, hk⟩ := mem_iUnion₂.mp hz'
    by_cases equal : j = k
    · exact notReachK (equal ▸ reachJ)
    · exact notReachK ((show G.Reachable i j from reachJ).trans
        ((adjacent j k).mpr ⟨equal, ⟨z, hj, hk⟩⟩).reachable)
  have follows {j k : I} (w : G.Walk j k) (reachJ : G.Reachable i j) :
      Relation.ReflTransGen (fun j k => (piece j ∩ piece k).Nonempty ∧ j ∈ same) j k := by
    induction w with
    | nil => exact .refl
    | cons edge tail ih =>
      exact (Relation.ReflTransGen.single ⟨((adjacent _ _).mp edge).2, reachJ⟩).trans
        (ih (reachJ.trans edge.reachable))
  have preconnected : IsPreconnected inside := by
    apply IsPreconnected.biUnion_of_reflTransGen (fun j _ => connectedPiece j)
    intro j hj k hk
    have jReach : G.Reachable i j := hj
    have kReach : G.Reachable i k := hk
    obtain ⟨w⟩ := jReach.symm.trans kReach
    exact follows w jReach
  change inside = connectedComponentIn region x
  apply (preconnected.subset_connectedComponentIn seedIn subset).antisymm
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union openInside openOutside disjoint
    ((connectedComponentIn_subset _ _).trans all)
    ⟨x, mem_connectedComponentIn (pieceIn i seed), seedIn⟩

/-- A checked strict seed sign propagates to the actual component computed
from the local overlap graph. -/
theorem SolvedMarkedCurve.sign_on_overlapSector {X I : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (G : SimpleGraph I) (piece : I → Set X)
    (cover : (⋃ j, piece j) = curve.nonzeroRegion) (openPiece : ∀ j, IsOpen (piece j))
    (connectedPiece : ∀ j, IsPreconnected (piece j))
    (adjacent : ∀ j k, G.Adj j k ↔ j ≠ k ∧ (piece j ∩ piece k).Nonempty)
    (i : I) {x : X} (seed : x ∈ piece i) :
    ((0 < curve.u x) → ∀ y ∈ overlapSector G piece i, 0 < curve.u y) ∧
    ((curve.u x < 0) → ∀ y ∈ overlapSector G piece i, curve.u y < 0) := by
  rw [overlapSector_eq_connectedComponentIn G piece cover openPiece connectedPiece adjacent i seed]
  have seedRegion : x ∈ curve.nonzeroRegion := cover ▸ mem_iUnion.mpr ⟨i, seed⟩
  exact sign_on_preconnected_sector isPreconnected_connectedComponentIn
    (curve.continuous_interior.mono (fun _ hy => (connectedComponentIn_subset _ _ hy).1))
    (fun _ hy => (connectedComponentIn_subset _ _ hy).2)
    (mem_connectedComponentIn seedRegion)

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.overlapSector_eq_connectedComponentIn
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.sign_on_overlapSector
