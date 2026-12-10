module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Assembly
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.AlgebraicFactor
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.RateContinuity

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology CatalanMeasure.Parametric
open scoped NNReal

/-- The separable exponential kernel bound and the height bound give the required estimate. -/
theorem estimates_from_exponential_kernel {P : Parameters} (C : Curve P)
    {δ θ L ρ r ε B : ℝ} (hB : 0 ≤ B) (hr : r + ε < ρ)
    (γ : ℝ → ℂ) (Λ : ℝ≥0) (hγ : LipschitzWith Λ γ)
    (h0 : (γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1)
    (h1 : (γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im)
    (hK : IsCompact (Beta.loop γ))
    (havoid : ∀ z ∈ Beta.loop γ, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1)
    (hheight : ∀ z ∈ Beta.loop γ, C.height (upperProjection z) ≤ r)
    (hbound : ∀ᶠ j : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ,
      ‖k‖ ≤ Real.exp (-δ * j) →
      Beta.D (Beta.nominal P j) (Complex.exp (φ * Complex.I)) k ≠ 0 ∧
      ∀ ξ ∈ Beta.loop γ, ∀ η ∈ Beta.loop γ,
        ‖Beta.kernel (Beta.nominal P j) (Complex.exp (φ * Complex.I)) k ξ η‖ ≤
          B * Real.exp (ε * j) * Real.exp (rowRate C ξ * j) * Real.exp (columnRate C η * j)) :
    KernelEstimates P δ θ L ρ := by
  obtain ⟨M, hM, hfactor⟩ := algebraic_density_bound hK (fun z hz => (havoid z hz).2)
  refine ⟨(2 * (Λ : ℝ)) * B * M, r + ε, hr, ?_⟩
  filter_upwards [hbound] with j hj
  intro φ hφ k hk
  obtain ⟨hD, hkernel⟩ := hj φ hφ k hk
  let α : ℂ → ℝ := fun z => B * Real.exp (ε * j) * Real.exp (rowRate C z * j)
  let β : ℂ → ℝ := fun z => Real.exp (columnRate C z * j)
  refine ⟨hD, γ, Λ, α, β, hγ, h0, h1, hpos, (fun _ => Real.exp_pos _), ?_, hkernel, ?_⟩
  · exact (Real.continuous_exp.comp ((continuous_columnRate C).mul continuous_const)).continuousOn
  · intro z hz
    have hdiag := weighted_density P C j (havoid z hz).1 (havoid z hz).2.1
    have hheightj : Real.exp (C.height (upperProjection z) * j) ≤ Real.exp (r * j) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hheight z hz) (Nat.cast_nonneg j))
    have hfac := hfactor z hz
    have hnonneg : 0 ≤ (2 * (Λ : ℝ)) * B * Real.exp (ε * j) := by positivity
    calc
      (2 * (Λ : ℝ)) * (α z * β z * ‖Beta.density (Beta.nominal P j) z‖) =
          ((2 * (Λ : ℝ)) * B * Real.exp (ε * j)) *
            (Real.exp (C.height (upperProjection z) * j) * ‖(1 - z ^ 2) ^ (-1 / 2 : ℂ)‖) := by
        dsimp [α, β]
        rw [← hdiag]
        ring
      _ ≤ ((2 * (Λ : ℝ)) * B * Real.exp (ε * j)) * (Real.exp (r * j) * M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hheightj hfac (norm_nonneg _) (Real.exp_pos _).le) hnonneg
      _ = ((2 * (Λ : ℝ)) * B * M) * Real.exp ((r + ε) * j) := by
        rw [add_mul, Real.exp_add]
        ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
