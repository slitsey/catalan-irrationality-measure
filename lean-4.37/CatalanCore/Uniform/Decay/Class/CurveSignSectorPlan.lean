module

public import CatalanCore.Uniform.Decay.Class.CurveSignPairingPlan
public import CatalanCore.Uniform.Decay.Class.CurveSignSectorOverlap
public import CatalanCore.Uniform.Decay.Class.CurveSignLocalOrders
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Set

/-- A scalar comparison names a seed in one local open piece.
The associated sector is computed from the finite overlap graph. -/
structure SectorSeed (n : ℕ) where
  piece : Fin n
  scalar : Nat
  receipt : Nat

def SectorSeed.readSign {n : ℕ} (seed : SectorSeed n) (values : BoundaryValueData) (zero : Nat) : Option Sign :=
  match LocalOrderCheck.comparisonWithZero values zero seed.scalar seed.receipt with
  | some .lt => some .neg
  | some .gt => some .pos
  | _ => none

theorem SectorSeed.readSign_sound {n : ℕ} (seed : SectorSeed n) {values : BoundaryValueData}
    {value : Nat → ℝ} (valid : values.Correct value)
    {zero : Nat} (zeroValue : value zero = 0) {sign : Sign}
    (read : seed.readSign values zero = some sign) : sign ≠ .zero ∧ sign.Holds (value seed.scalar) := by
  cases receipt : values.comparisons.toList[seed.receipt]? with
  | none => simp [SectorSeed.readSign, LocalOrderCheck.comparisonWithZero, receipt] at read
  | some row =>
    by_cases indices : row.lhs = seed.scalar ∧ row.rhs = zero
    · have relation := valid row (List.mem_of_getElem? receipt)
      rw [indices.1, indices.2, zeroValue] at relation
      cases order : row.relation <;>
        simp [SectorSeed.readSign, LocalOrderCheck.comparisonWithZero, receipt, indices, order] at read
      · subst sign
        exact ⟨by decide, by simpa only [Sign.Holds, Ordered, order] using relation⟩
      · subst sign
        exact ⟨by decide, by simpa only [Sign.Holds, Ordered, order] using relation⟩
    · simp [SectorSeed.readSign, LocalOrderCheck.comparisonWithZero, receipt, indices] at read

def SectorSeed.pieces {n : ℕ} (seed : SectorSeed n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Array Nat :=
  (((reachableWithin G seed.piece n).sort (· ≤ ·)).map Fin.val).toArray

def SectorSeed.plan {n : ℕ} (seed : SectorSeed n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (values : BoundaryValueData) (zero : Nat) : Option PairingSector :=
  (seed.readSign values zero).map fun sign => ⟨seed.pieces G, sign⟩

def checkSectorSeeds {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (values : BoundaryValueData) (zero : Nat) (seeds : List (SectorSeed n)) : Bool :=
  let representatives := seeds.map (fun seed => componentRepresentative G seed.piece)
  seeds.all (fun seed => (seed.readSign values zero).isSome) &&
    decide (representatives.Nodup ∧ representatives.toFinset = componentRepresentatives G)

/-- Every computed component has exactly one seed. This uses graph reachability
and the finite comparison list, with no geometric sign in the computation. -/
theorem checkSectorSeeds_coverage {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (values : BoundaryValueData) (zero : Nat) (seeds : List (SectorSeed n))
    (checked : checkSectorSeeds G values zero seeds = true) :
    ∀ i : Fin n, ∃ seed ∈ seeds, G.Reachable i seed.piece ∧ (seed.readSign values zero).isSome = true := by
  simp only [checkSectorSeeds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  intro i
  have vertex : componentRepresentative G i ∈ componentRepresentatives G :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [← checked.2.2, List.mem_toFinset, List.mem_map] at vertex
  obtain ⟨seed, inSeeds, eq⟩ := vertex
  exact ⟨seed, inSeeds, (componentRepresentative_eq_iff G).mp eq.symm, checked.1 seed inSeeds⟩

/-- The computed piece list is exactly the graph component, and the checked
seed sign holds on its entire actual normalized sector. -/
theorem SolvedMarkedCurve.sector_seed_plan_sound {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (piece : Fin n → Set X) (cover : (⋃ j, piece j) = curve.nonzeroRegion)
    (openPiece : ∀ j, IsOpen (piece j)) (connectedPiece : ∀ j, IsPreconnected (piece j))
    (adjacent : ∀ j k, G.Adj j k ↔ j ≠ k ∧ (piece j ∩ piece k).Nonempty)
    (seed : SectorSeed n) {values : BoundaryValueData} {value : Nat → ℝ}
    (valid : values.Correct value) {zero : Nat} (zeroValue : value zero = 0)
    {x : X} (atSeed : x ∈ piece seed.piece) (seedValue : curve.u x = value seed.scalar)
    {result : PairingSector} (produced : seed.plan G values zero = some result) :
    (∀ i : Fin n, i.val ∈ result.pieces.toList ↔ G.Reachable seed.piece i) ∧
      (∀ y ∈ connectedComponentIn curve.nonzeroRegion x, result.sign.Holds (curve.u y)) := by
  cases read : seed.readSign values zero with
  | none => simp [SectorSeed.plan, read] at produced
  | some sign =>
    simp only [SectorSeed.plan, read, Option.map_some, Option.some.injEq] at produced
    subst result
    constructor
    · intro i
      change i.val ∈ ((reachableWithin G seed.piece n).sort (· ≤ ·)).map Fin.val ↔ _
      rw [List.mem_map]
      constructor
      · rintro ⟨j, hj, eq⟩
        obtain rfl : j = i := Fin.ext eq
        exact ((mem_reachableWithin_card_iff G).mp (by simpa using hj)).symm
      · intro path
        exact ⟨i, by simpa using (mem_reachableWithin_card_iff G).mpr path.symm, rfl⟩
    · rw [← overlapSector_eq_connectedComponentIn G piece cover openPiece connectedPiece adjacent seed.piece atSeed]
      have signAt := seed.readSign_sound valid zeroValue read
      have propagate := curve.sign_on_overlapSector G piece cover openPiece connectedPiece adjacent seed.piece atSeed
      rw [← seedValue] at signAt
      cases sign with
      | neg => exact propagate.2 signAt.2
      | zero => exact False.elim (signAt.1 rfl)
      | pos => exact propagate.1 signAt.2

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.sector_seed_plan_sound
