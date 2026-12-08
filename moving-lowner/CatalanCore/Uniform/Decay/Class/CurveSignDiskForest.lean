module

public import CatalanCore.Carried.PlanarSeparation.Root
public import CatalanCore.Uniform.Decay.Class.CurveSignCutMaximum
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Set Metric TauCeti

/-- The bounded inside of a level Jordan curve in planar bank coordinates is
at the level whenever its closed filled hull lies within the bank. -/
theorem SolvedMarkedCurve.jordanInside_eq_zero {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (coordinates : X ≃ₜ ℂ) {C : Set ℂ}
    (jordan : IsJordanCurve C)
    (contained : coordinates ⁻¹' filledHull C ⊆ curve.interior)
    (boundary : EqOn curve.u (fun _ => 0) (coordinates ⁻¹' C)) :
    EqOn curve.u (fun _ => 0) (coordinates ⁻¹' (filledHull C \ C)) := by
  have openInside : IsOpen (filledHull C \ C) := jordan.isCompact.isClosed.isOpen_filledHull_sdiff
  have boundedInside : Bornology.IsBounded (filledHull C \ C) :=
    (isBounded_filledHull.mpr jordan.isCompact.isBounded).subset sdiff_subset
  apply curve.eqOn_zero_of_compact_frontier (openInside.preimage coordinates.continuous)
  · rw [← coordinates.preimage_closure]
    exact coordinates.isCompact_preimage.mpr boundedInside.isCompact_closure
  · rw [← coordinates.preimage_closure, jordan.closure_filledHull_sdiff]
    exact contained
  · rwa [← coordinates.preimage_frontier, jordan.frontier_filledHull_sdiff]

/-- An actual complementary face cannot be the bounded inside of a level Jordan
curve whose filled hull is contained in the planar bank. -/
theorem SolvedMarkedCurve.no_jordan_complementary_inside {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (coordinates : X ≃ₜ ℂ) {C : Set ℂ}
    (jordan : IsJordanCurve C)
    (contained : coordinates ⁻¹' filledHull C ⊆ curve.interior)
    (boundary : EqOn curve.u (fun _ => 0) (coordinates ⁻¹' C))
    (offLevel : ∀ x ∈ coordinates ⁻¹' (filledHull C \ C), curve.u x ≠ 0) : False := by
  obtain ⟨z, hz⟩ := jordan.nonempty_filledHull_sdiff
  have inside : coordinates.symm z ∈ coordinates ⁻¹' (filledHull C \ C) := by
    simpa using hz
  exact offLevel _ inside (curve.jordanInside_eq_zero coordinates jordan contained boundary inside)

/-- Closing a proper crosscut along the circle gives its inside and outside.
Within the open disc, both frontiers are precisely the open crosscut. -/
theorem crosscut_frontiers_in_open_disc
    {c : ℝ → ℂ} {a b radius α β : ℝ} {centre : ℂ}
    (ordered : a < b) (continuous : ContinuousOn c (Icc a b)) (injective : InjOn c (Icc a b))
    (interior : ∀ t ∈ Ioo a b, c t ∈ ball centre radius)
    (start : c a = circleMap centre radius β) (finish : c b = circleMap centre radius α)
    (arc : |β - α| < 2 * Real.pi) :
    let loop := Contour.arcLoop c b centre radius α β '' uIcc a (b + 1)
    (frontier (filledHull loop \ loop) ∩ ball centre radius = c '' Ioo a b) ∧
      (frontier (filledHull loop)ᶜ ∩ ball centre radius = c '' Ioo a b) := by
  dsimp only
  have hj := Contour.isJordanCurve_image_arcLoop ordered continuous injective interior start finish arc
  have trace :
      (Contour.arcLoop c b centre radius α β '' uIcc a (b + 1)) ∩ ball centre radius =
        c '' Ioo a b := by
    ext z
    constructor
    · rintro ⟨hz, hzball⟩
      by_contra missing
      have offArc : z ∉ c '' Icc a b := by
        rintro ⟨t, ht, rfl⟩
        have ha : a < t := ht.1.lt_of_ne (fun h => by
          have htBall := hzball
          rw [← h, start] at htBall
          exact circleMap_notMem_ball centre radius β htBall)
        have hb : t < b := ht.2.lt_of_ne (fun h => by
          have htBall := hzball
          rw [h, finish] at htBall
          exact circleMap_notMem_ball centre radius α htBall)
        exact missing ⟨t, ⟨ha, hb⟩, rfl⟩
      exact Contour.notMem_image_arcLoop (β := β) ordered.le finish hzball offArc hz
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, interior t ht⟩
      rw [Contour.image_arcLoop ordered.le finish]
      exact Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  rw [hj.frontier_filledHull_sdiff, frontier_compl, hj.frontier_filledHull]
  exact ⟨trace, trace⟩

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.jordanInside_eq_zero
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.crosscut_frontiers_in_open_disc

