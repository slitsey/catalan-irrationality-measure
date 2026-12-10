module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.GluedJumps
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.RowEstimates

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

/-- A holomorphic left multiplier preserves every required physical order at a marked end. -/
theorem modelRow_ends {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1)
    (o : Offset P) (parity : Fin 2) (T : Transition X.cover 4)
    (hT : ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
      T.Q i j z = (X.chart i).M κ t o parity z * ((X.chart j).M κ t o parity z)⁻¹)
    {a : Fin 4 → ℂ} {h : Fin X.count → ℂ → Fin 4 → ℂ} (hh : T.IsRow a h) :
    ∀ p ∈ C.toEnds.endOrder, ∀ r, ∃ A : ℝ, ∀ᶠ z in 𝓝 (p.1 : ℂ), z.im ≠ 0 →
      ‖modelRow X κ t o parity h r z‖ ≤ A * ‖z - p.1‖ ^ p.2 r := by
  classical
  intro p hp r
  obtain ⟨i, hpi⟩ := X.cover.covers (p.1 : ℂ)
  have hc : ContinuousAt (h i) (p.1 : ℂ) :=
    ((hh.holo i).continuousOn _ hpi).continuousAt ((X.cover.isOpen i).mem_nhds hpi)
  obtain ⟨H, hH, hnorm⟩ := eventually_norm_le_of_continuousAt hc
  have hend : ∀ s : Fin 4, ∃ B : ℝ, ∀ᶠ z in 𝓝 (p.1 : ℂ), z.im ≠ 0 →
      ‖(X.chart i).M κ t o parity z s r‖ ≤ B * ‖z - p.1‖ ^ p.2 r := by
    intro s
    exact ((X.chart i).model_type κ t hκ ht o parity s).ends p hp (X.U_subset_large i hpi) r
  choose B hB using hend
  have hall : ∀ᶠ z in 𝓝 (p.1 : ℂ), ∀ s : Fin 4, z.im ≠ 0 →
      ‖(X.chart i).M κ t o parity z s r‖ ≤ B s * ‖z - p.1‖ ^ p.2 r := by
    rw [Filter.eventually_all]
    exact hB
  refine ⟨H * ∑ s : Fin 4, |B s|, ?_⟩
  filter_upwards [hall, hnorm, (X.cover.isOpen i).mem_nhds hpi] with z hz hznorm hzi
  intro him
  rw [congrFun (modelRow_eq X hκ ht o parity T hT hh i hzi him) r]
  apply row_component_le _ _ _ _ _ _ hH.le hznorm
  intro s
  exact (hz s him).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) _))

end Solves
end CatalanCore.Uniform.Decay.Machine.RH
