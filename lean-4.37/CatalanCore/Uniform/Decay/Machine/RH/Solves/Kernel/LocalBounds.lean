module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- The gap character always lies on the unit circle. -/
theorem norm_gapPhase {P : Parameters} (C : Curve P) (j : ℕ) : ‖gapPhase C j‖ = 1 := by
  simp [gapPhase, Complex.norm_exp]

/-- Local convergence and the bounded models uniformly control normalized frames and inverses. -/
theorem local_normalized_bounds {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) (i : Fin X.count) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ X.large i \ marked C) :
    ∃ B > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ,
      ‖k‖ ≤ Real.exp (-δ * j) → ∀ o z, z ∈ K → z.im ≠ 0 →
        ‖(X.chart i).F j t k o z * lensMatrix P D j t k o z * (outer C j z)⁻¹‖ ≤ B ∧
        ‖((X.chart i).F j t k o z * lensMatrix P D j t k o z * (outer C j z)⁻¹)⁻¹‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := (X.chart i).model_bounded K hK hKU
  refine ⟨B + 1, by positivity, ?_⟩
  filter_upwards [(X.chart i).limit K hK hKU 1 (by norm_num),
    (X.chart i).inverse_limit K hK hKU 1 (by norm_num)] with j hj hji
  intro t ht k hk o z hz hz0
  obtain ⟨hm, hmi⟩ := hb (gapPhase C j) t (norm_gapPhase C j) ht o
    ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ z hz hz0
  constructor
  · have hh := norm_le_norm_sub_add
      ((X.chart i).F j t k o z * lensMatrix P D j t k o z * (outer C j z)⁻¹)
      ((X.chart i).M (gapPhase C j) t o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ z)
    have hd := hj t ht k hk o z hz hz0
    linarith
  · have hh := norm_le_norm_sub_add
      (((X.chart i).F j t k o z * lensMatrix P D j t k o z * (outer C j z)⁻¹)⁻¹)
      (((X.chart i).M (gapPhase C j) t o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ z)⁻¹)
    have hd := hji t ht k hk o z hz hz0
    linarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

