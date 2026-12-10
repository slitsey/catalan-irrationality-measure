module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneGaugeExact
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneGaugeDet
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OnePhysical
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Algebra

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- One fixed disc supports every sufficiently large physical one frame and all offsets. -/
theorem one_exact_family {P : Parameters} (hP : Admissible P) (C : Curve P) {ρ : ℝ}
    (hρ : 0 < ρ) (hL : ρ < 1 - C.s₂) (hR : ρ < C.m₁ - 1) :
    ∃ H : ℕ → ℂ → Mat,
      (∀ j, AnalyticOnNhd ℂ (H j) (ball (1 : ℂ) ρ)) ∧
      (∀ j z, z ∈ ball (1 : ℂ) ρ → IsUnit (H j z)) ∧
      (∀ j z, z ∈ ball (1 : ℂ) ρ → z.im ≠ 0 → H j z = oneRawGauge C j z) ∧
      ∃ start : ℕ, ∀ j ≥ start, ∀ o : Offset P, ∀ t k : ℂ,
        OneFrame (ball (1 : ℂ) ρ) (Beta.tuple P j o) t k
          (fun z => H j z * onePhysicalRaw (Beta.tuple P j o) t k z) := by
  choose H hH hHu he using (fun j : ℕ => one_principal_unit_gauge C j hρ hL hR)
  have hHa : ∀ j, AnalyticOnNhd ℂ (H j) (ball (1 : ℂ) ρ) := by
    intro j z hz
    exact (hH j).analyticAt (isOpen_ball.mem_nhds hz)
  obtain ⟨start, hstart⟩ := Filter.eventually_atTop.mp (StepsProof.eventually_offsets_adm hP)
  refine ⟨H, hHa, hHu, he, start, ?_⟩
  intro j hj o t k
  exact (one_physical_frame C (hstart j hj o) t k hL hR).left_gauge (hHa j) (hHu j)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
