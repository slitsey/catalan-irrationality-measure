module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Integral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Filter Topology MeasureTheory Complex
open scoped NNReal

noncomputable def pathIntegral (γ : ℝ → ℂ) (f : ℂ → ℂ) : ℂ :=
  ∫ s : ℝ in (0 : ℝ)..1, f (γ s) * deriv γ s

def reflectedPath (γ : ℝ → ℂ) : ℝ → ℂ := fun s => (starRingEnd ℂ) (γ s)

noncomputable def contourIntegral (γ : ℝ → ℂ) (f : ℂ → ℂ) : ℂ :=
  pathIntegral γ f - pathIntegral (reflectedPath γ) f

theorem reflectedPath_lipschitz {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ) :
    LipschitzWith Λ (reflectedPath γ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [reflectedPath, dist_eq_norm, ← map_sub] using hγ.dist_le_mul x y

theorem path_mem_loop (γ : ℝ → ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : γ s ∈ loop γ :=
  Or.inl ⟨s, hs, rfl⟩

theorem reflectedPath_mem_loop (γ : ℝ → ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    reflectedPath γ s ∈ loop γ := Or.inr ⟨γ s, ⟨s, hs, rfl⟩, rfl⟩

/-- The norm of an integral on a unit parameter interval is bounded by its Lipschitz speed. -/
theorem pathIntegral_norm_le {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    (f : ℂ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ‖f (γ s)‖ ≤ B) : ‖pathIntegral γ f‖ ≤ B * Λ := by
  have hh : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖f (γ s) * deriv γ s‖ ≤ B * Λ := by
    intro s hs
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    rw [norm_mul]
    exact mul_le_mul (hf s ⟨hs.1.le, hs.2⟩) (norm_deriv_le_of_lipschitz hγ)
      (norm_nonneg _) hB
  simpa [pathIntegral] using intervalIntegral.norm_integral_le_of_norm_le_const hh

theorem contourIntegral_norm_le {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    (f : ℂ → ℂ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ z ∈ loop γ, ‖f z‖ ≤ B) :
    ‖contourIntegral γ f‖ ≤ (2 * Λ) * B := by
  have hu := pathIntegral_norm_le hγ f hB (fun s hs => hf _ (path_mem_loop γ hs))
  have hl := pathIntegral_norm_le (reflectedPath_lipschitz hγ) f hB
    (fun s hs => hf _ (reflectedPath_mem_loop γ hs))
  exact (norm_sub_le _ _).trans (by linarith)

theorem pathIntegral_const_mul (γ : ℝ → ℂ) (a : ℂ) (f : ℂ → ℂ) :
    pathIntegral γ (fun z => a * f z) = a * pathIntegral γ f := by
  simp only [pathIntegral, mul_assoc, intervalIntegral.integral_const_mul]

theorem contourIntegral_const_mul (γ : ℝ → ℂ) (a : ℂ) (f : ℂ → ℂ) :
    contourIntegral γ (fun z => a * f z) = a * contourIntegral γ f := by
  simp only [contourIntegral, pathIntegral_const_mul, mul_sub]

theorem pathIntegral_norm_le_of_speed {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    (f : ℂ → ℂ) {B : ℝ} (hf : ∀ s ∈ Icc (0 : ℝ) 1, ‖f (γ s)‖ * Λ ≤ B) :
    ‖pathIntegral γ f‖ ≤ B := by
  have hh : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖f (γ s) * deriv γ s‖ ≤ B := by
    intro s hs
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hγ) (norm_nonneg _)).trans
      (hf s ⟨hs.1.le, hs.2⟩)
  simpa [pathIntegral] using intervalIntegral.norm_integral_le_of_norm_le_const hh
end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof


