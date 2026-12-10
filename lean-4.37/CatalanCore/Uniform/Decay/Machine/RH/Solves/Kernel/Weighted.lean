module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Diagonal

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Metric

/-- A local comparison of the positive weight removes the diagonal singularity uniformly. -/
theorem kernel_bound_of_numerator {K U : Set ℂ} {f : ℂ → ℂ → ℂ} {a b : ℂ → ℝ}
    {A R T : ℝ} (hR : 0 < R) (hT : 1 ≤ T)
    (hA : 0 ≤ A) (ha : ∀ ξ ∈ K, 0 ≤ a ξ) (hb : ∀ η ∈ U, 0 ≤ b η)
    (hKU : K ⊆ U) (hballs : ∀ ξ ∈ K, ball ξ R ⊆ U)
    (hf : ∀ ξ ∈ K, DifferentiableOn ℂ (f ξ) (ball ξ R))
    (hnum : ∀ ξ ∈ K, ∀ η ∈ U, ‖(η - ξ) * f ξ η‖ ≤ A * a ξ * b η)
    (hcompare : ∀ ξ ∈ K, ∀ η ∈ K ∩ ball ξ R, ∀ w ∈ ball ξ R, b w ≤ T * b η) :
    ∀ ξ ∈ K, ∀ η ∈ K, ‖f ξ η‖ ≤ (A * T / R) * a ξ * b η := by
  intro ξ hξ η hη
  have haξ := ha ξ hξ
  have hbη := hb η (hKU hη)
  by_cases hnear : η ∈ ball ξ R
  · have hh := norm_of_linear_factor_bound (f ξ) ξ η R (A * a ξ * (T * b η)) hR (hf ξ hξ)
      (fun w hw => (hnum ξ hξ w (hballs ξ hξ hw)).trans
        (mul_le_mul_of_nonneg_left (hcompare ξ hξ η ⟨hη, hnear⟩ w hw) (by positivity))) hnear
    convert hh using 1 <;> ring
  · have hdist : R ≤ ‖η - ξ‖ := by simpa [mem_ball, dist_eq_norm] using hnear
    have hn : 0 < ‖η - ξ‖ := lt_of_lt_of_le hR hdist
    have hh := hnum ξ hξ η (hKU hη)
    rw [norm_mul] at hh
    have hbase : ‖f ξ η‖ ≤ A * a ξ * b η / R := by
      apply (le_div_iff₀ hR).mpr
      nlinarith [norm_nonneg (f ξ η)]
    apply hbase.trans
    have hprod : 0 ≤ A * a ξ * b η := by positivity
    calc
      A * a ξ * b η / R ≤ (A * a ξ * b η * T) / R :=
        div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hT hprod]) hR.le
      _ = (A * T / R) * a ξ * b η := by ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

