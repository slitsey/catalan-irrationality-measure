module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Algebra
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.CauchyLocalBound

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology MeasureTheory Set
open scoped Matrix.Norms.Operator

/-- The Cauchy primitive with additive jump equal to its analytic density. -/
noncomputable def primitive (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * Beta.cauchy f z

theorem primitive_holo {f : ℝ → ℂ} (hf : Integrable f) :
    DifferentiableOn ℂ (primitive f) {z | z.im ≠ 0} := by
  exact (Beta.differentiableOn_cauchy hf).const_mul _

theorem primitive_jump {f₀ : ℝ → ℂ} (hf₀ : Integrable f₀) {f : ℂ → ℂ} {x : ℝ}
    (hf : AnalyticAt ℂ f (x : ℂ)) (hmatch : ∀ᶠ s : ℝ in 𝓝 x, f₀ s = f (s : ℂ)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → primitive f₀ z = F z) ∧
      (z.im < 0 → primitive f₀ z + f z = F z) := by
  obtain ⟨F, hF, hrel⟩ := Beta.cauchy_jump hf₀ hf hmatch
  have hden : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hinv := inv_mul_cancel₀ hden
  refine ⟨fun z => (2 * Real.pi * Complex.I)⁻¹ * F z, analyticAt_const.mul hF, ?_⟩
  intro z
  constructor
  · intro hz
    unfold primitive
    rw [(hrel z).1 hz]
  · intro hz
    unfold primitive
    linear_combination (2 * Real.pi * Complex.I : ℂ)⁻¹ * (hrel z).2 hz - f z * hinv

theorem primitive_locally_bounded {f₀ : ℝ → ℂ} (hf₀ : Integrable f₀) {f : ℂ → ℂ} {x : ℝ}
    (hf : AnalyticAt ℂ f (x : ℂ)) (hmatch : ∀ᶠ s : ℝ in 𝓝 x, f₀ s = f (s : ℂ)) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝 (x : ℂ), z.im ≠ 0 → ‖primitive f₀ z‖ ≤ B := by
  obtain ⟨B, hB⟩ := Beta.cauchy_locally_bounded hf₀ hf hmatch
  refine ⟨‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ * B, ?_⟩
  filter_upwards [hB] with z hz him
  rw [primitive, norm_mul]
  exact mul_le_mul_of_nonneg_left (hz him) (norm_nonneg _)

/-- Assemble the five scalar primitives into the terminating triangular frame.
The density in an iterated entry loses the lower row primitive times the column jump. -/
theorem triangular_primitive_jump {a₀ b₀ c₀ d₀ e₀ : ℝ → ℂ}
    (ha₀ : Integrable a₀) (hb₀ : Integrable b₀) (hc₀ : Integrable c₀)
    (hd₀ : Integrable d₀) (he₀ : Integrable e₀)
    {a b c d e : ℂ → ℂ} {x : ℝ}
    (ha : AnalyticAt ℂ a (x : ℂ)) (hb : AnalyticAt ℂ b (x : ℂ))
    (hc : AnalyticAt ℂ c (x : ℂ)) (hd : AnalyticAt ℂ d (x : ℂ)) (he : AnalyticAt ℂ e (x : ℂ))
    (hma : ∀ᶠ s : ℝ in 𝓝 x, a₀ s = a (s : ℂ)) (hmb : ∀ᶠ s : ℝ in 𝓝 x, b₀ s = b (s : ℂ))
    (hmc : ∀ᶠ s : ℝ in 𝓝 x, c₀ s = c (s : ℂ)) (hmd : ∀ᶠ s : ℝ in 𝓝 x, d₀ s = d (s : ℂ))
    (hme : ∀ᶠ s : ℝ in 𝓝 x, e₀ s = e (s : ℂ)) :
    ∃ H : ℂ → Mat, AnalyticAt ℂ H (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → triangular (primitive a₀ z) (primitive b₀ z) (primitive c₀ z)
        (primitive d₀ z) (primitive e₀ z) = H z) ∧
      (z.im < 0 → triangular (primitive a₀ z) (primitive b₀ z) (primitive c₀ z)
        (primitive d₀ z) (primitive e₀ z) *
        triangular (a z) (b z) (c z) (d z - primitive a₀ z * c z)
          (e z - primitive b₀ z * c z) = H z) := by
  obtain ⟨A, hA, hjA⟩ := primitive_jump ha₀ ha hma
  obtain ⟨B, hB, hjB⟩ := primitive_jump hb₀ hb hmb
  obtain ⟨C, hC, hjC⟩ := primitive_jump hc₀ hc hmc
  obtain ⟨D, hD, hjD⟩ := primitive_jump hd₀ hd hmd
  obtain ⟨E, hE, hjE⟩ := primitive_jump he₀ he hme
  refine ⟨fun z => triangular (A z) (B z) (C z) (D z) (E z), triangular_analytic hA hB hC hD hE, ?_⟩
  intro z
  dsimp only
  constructor
  · intro hz
    rw [(hjA z).1 hz, (hjB z).1 hz, (hjC z).1 hz, (hjD z).1 hz, (hjE z).1 hz]
  · intro hz
    rw [triangular_mul, ← (hjA z).2 hz, ← (hjB z).2 hz, ← (hjC z).2 hz,
      ← (hjD z).2 hz, ← (hjE z).2 hz]
    congr 1 <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
