module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem
public import CatalanCore.Uniform.Decay.Machine.RH.Curve

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- The step identity needs only a bound on the coefficient it evaluates. -/
theorem step_bound_of_coefficient {p : Beta.Tuple} (hp : p.Adm) (m : Beta.Move)
    (hm : (m.step p).Adm) {t k : ℂ} {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hY : Beta.IsSol p t k Y) (hD : Beta.D p t k ≠ 0) (R : ℝ)
    (hb : ∀ c : ℂ, Tendsto (Beta.Move.value p Y m) m.place (𝓝 c) →
      Beta.Move.factor p m * ‖c‖ ≤ R) :
    ‖Beta.D (m.step p) t k‖ ≤ R * ‖Beta.D p t k‖ := by
  obtain ⟨c, hc, heq⟩ := Beta.step_eq hp m hm hY hD
  rw [heq]
  exact mul_le_mul_of_nonneg_right (hb c hc) (norm_nonneg _)

/-- A pointwise separable kernel bound with strict contraction gives the whole disc. -/
theorem disc_of_kernel_bound {P : Parameters} (hP : Admissible P) {j : ℕ} (hj : 0 < j)
    {t k : ℂ} (hD : Beta.D (Beta.nominal P j) t k ≠ 0)
    (γ : ℝ → ℂ) (Λ : NNReal) (hγ : LipschitzWith Λ γ)
    (h0 : (γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1)
    (h1 : (γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).im)
    (α β : ℂ → ℝ) (hβ : ∀ z, 0 < β z) (hβc : ContinuousOn β (Beta.loop γ))
    (hK : ∀ ξ ∈ Beta.loop γ, ∀ η ∈ Beta.loop γ,
      ‖Beta.kernel (Beta.nominal P j) t k ξ η‖ ≤ α ξ * β η)
    (ρ : ℝ) (hsmall : ∃ r < (1 : ℝ), ∀ ξ ∈ Beta.loop γ,
      Real.exp (-ρ * j) * (2 * Λ) * (α ξ * β ξ * ‖Beta.density (Beta.nominal P j) ξ‖) ≤ r) :
    ∀ d : ℂ, ‖d‖ ≤ Real.exp (-ρ * j) → Beta.E P j t k d ≠ 0 := by
  intro d hd
  apply Beta.disc hP hj hD γ Λ hγ h0 h1 hi α β hβ hβc hK
  obtain ⟨r, hr, hb⟩ := hsmall
  refine ⟨r, hr, ?_⟩
  intro ξ hξ
  have hαβ : 0 ≤ α ξ * β ξ := (norm_nonneg _).trans (hK ξ hξ ξ hξ)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 2 * Λ))
    (mul_nonneg hαβ (norm_nonneg _))).trans (hb ξ hξ)

#print axioms step_bound_of_coefficient
#print axioms disc_of_kernel_bound

end CatalanCore.Uniform.Decay.Machine.RH
