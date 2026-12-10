module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Phases
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Arc
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Defs

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix
open scoped Matrix.Norms.Operator

namespace Solves

/-- Local transition matrices of the limiting problem, including the map back to its four sheets. -/
structure Model (e : Ends) (O K : Type) [TopologicalSpace K] (c : Cover O) where
  offsets : ℕ
  v : Fin offsets → ℤ
  w : Fin offsets → K → ℂ → Fin 9 → Fin 4 → ℂ → ℂ
  analytic : ∀ o κ t, ‖t‖ = 1 → ∀ I, ∀ x ∈ e.interval I, ∀ k,
    AnalyticAt ℂ (w o κ t I k) x ∧ w o κ t I k x ≠ 0
  product : ∀ o κ t, ‖t‖ = 1 → ∀ I, ∃ d : ℂ, ‖d‖ = 1 ∧
    ∀ x ∈ e.interval I, ∏ k, w o κ t I k x = d
  relative : ∀ o κ κ' t t', ‖t‖ = 1 → ‖t'‖ = 1 →
    ∃ u : Fin 9 → Fin 4 → ℂ, (∀ I k, ‖u I k‖ = 1) ∧
    (∀ I k z, w o κ' t' I k z = u I k * w o κ t I k z) ∧
    (u 1 0 = 1 ∧ u 1 2 = 1) ∧ (u 7 0 = (t' / t)⁻¹ ∧ u 7 2 = t' / t)
  T : Fin offsets → K → ℝ → Transition c 4
  B : ℝ
  bounded : ∀ o κ φ i j, ∀ z ∈ c.U i ∩ c.U j, ‖(T o κ φ).Q i j z‖ ≤ B
  continuous : ∀ o κ φ, ∀ ε > 0, ∀ᶠ p : K × ℝ in 𝓝 (κ, φ), ∀ i j,
    ∀ z ∈ c.U i ∩ c.U j, ‖(T o p.1 p.2).Q i j z - (T o κ φ).Q i j z‖ ≤ ε
  row : Fin offsets → K → ℝ → (O → ℂ → Fin 4 → ℂ) → Fin 4 → ℂ → ℂ
  row_solves : ∀ o κ φ h, (T o κ φ).IsRow 0 h →
    e.LimitRow (v o) (w o κ (Complex.exp (φ * Complex.I))) (row o κ φ h)
  row_zero : ∀ o κ φ h, (T o κ φ).IsRow 0 h →
    (∀ z k, z.im ≠ 0 → row o κ φ h k z = 0) → ∀ i, ∀ z ∈ c.U i, h i z = 0

/-- Once the local model is specified, choose one arc good for every offset and gap phase. -/
theorem Model.good_arc {e : Ends} {O K : Type} [TopologicalSpace K] {c : Cover O}
    (M : Model e O K c) : ∃ θ L : ℝ, 0 < L ∧ ∀ o κ φ, φ ∈ Icc θ (θ + L) →
      ∀ h, (M.T o κ φ).IsRow 0 h → ∀ i, ∀ z ∈ c.U i, h i z = 0 := by
  obtain ⟨S, hS⟩ := finite_bad_phases e M.v M.w M.analytic M.product M.relative
  obtain ⟨θ, L, hL, havoid⟩ := exists_phase_arc S
  refine ⟨θ, L, hL, ?_⟩
  intro o κ φ hφ h hh
  apply M.row_zero o κ φ h hh
  exact hS o κ (Complex.exp (φ * Complex.I)) (by simp [Complex.norm_exp])
    (havoid φ hφ) (M.row o κ φ h) (M.row_solves o κ φ h hh)

end Solves
end CatalanCore.Uniform.Decay.Machine.RH
