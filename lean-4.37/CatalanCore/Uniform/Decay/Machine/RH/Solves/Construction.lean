module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Assembly
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdgeFrame
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Cover
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.LocalBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Regular
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Model
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Compactness
public import CatalanCore.Uniform.Decay.Machine.RH.Airy
public import CatalanCore.Uniform.Decay.Machine.RH.HardEdge
public import CatalanCore.Uniform.Decay.Machine.RH.Signs

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace Solves

/-- The local frames give uniform physical coefficient and kernel estimates on one good arc. -/
theorem curve_estimates {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ L : ℝ, 0 < L ∧ Estimates P C δ θ L := by
  obtain ⟨D, hD⟩ := adapted_lenses hP C hδ
  have hs : ∀ i : Fin 6, ∃ U : Set ℂ, (simplePoint C i : ℂ) ∈ U ∧ Nonempty (Local P C δ D U) := by
    intro i
    exact simple_end_chart hP C hδ D hD (simplePoint C i) (simplePair i).1 (simplePair i).2
      ⟨i, rfl, by simp⟩
  have hzero := marked_chart hP C hδ D hD (some (0 : Fin 2))
  have hone := marked_chart hP C hδ D hD (some (1 : Fin 2))
  have hnegative := hard_edge_chart hP C hδ D hD
  have hpoint : ∀ z : ℂ, ∃ U : Set ℂ, z ∈ U ∧ Nonempty (Local P C δ D U) := by
    intro z
    by_cases hz : z ∈ marked C
    · simp only [marked, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz
      · simpa [hz, simplePoint] using hs 0
      · simpa [hz] using hnegative
      · simpa [hz, simplePoint] using hs 1
      · simpa [hz] using hzero
      · simpa [hz, simplePoint] using hs 2
      · simpa [hz, simplePoint] using hs 3
      · simpa [hz] using hone
      · simpa [hz, simplePoint] using hs 4
      · simpa [hz, simplePoint] using hs 5
    · exact contour_chart hP C hδ D hD z hz
  have hinfty := marked_chart hP C hδ D hD none
  obtain ⟨X⟩ := finite_charts C δ D hpoint hinfty
  obtain ⟨θ, L, hL, hregular⟩ := regular_arc C
  have hX := bounds_of_local_charts hP C hδ hL D hD X hregular
  refine ⟨θ, L, hL, ?_⟩
  exact ⟨steps_of_local_bounds hP C hδ hL D hD X hX,
    fun ρ hρ => kernel_of_local_bounds hP C hδ hL D hD X hX hρ⟩

/-- Assemble the exact quantifiers after constructing the local estimates. -/
theorem curve_solves_from_estimates {P : Parameters} (hP : Admissible P) (C : Curve P)
    {ρ : ℝ} (hρ : C.Reaches ρ) :
    ∀ δ > (0 : ℝ), ∃ θ L : ℝ, 0 < L ∧ ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
      (∀ i < (Beta.word P).length, Beta.D (Beta.tuple P j i) (Complex.exp (φ * Complex.I)) k ≠ 0 ∧
        ‖Beta.D (Beta.tuple P j (i + 1)) (Complex.exp (φ * Complex.I)) k‖ ≤
          Real.exp ((((Beta.word P)[i]?.map fun m => P.n0 * C.exponent m).getD 0 + ε) * j) *
            ‖Beta.D (Beta.tuple P j i) (Complex.exp (φ * Complex.I)) k‖) ∧
      ∀ d : ℂ, ‖d‖ ≤ Real.exp (-ρ * j) → Beta.E P j (Complex.exp (φ * Complex.I)) k d ≠ 0 := by
  intro δ hδ
  obtain ⟨θ, L, hL, h⟩ := curve_estimates hP C hδ
  exact ⟨θ, L, hL, h.solves hP C hρ⟩

end Solves
end CatalanCore.Uniform.Decay.Machine.RH

