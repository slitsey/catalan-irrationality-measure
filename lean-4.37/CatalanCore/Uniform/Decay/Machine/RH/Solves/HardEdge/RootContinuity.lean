module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Geometry
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootOrders

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology

theorem norm_sq_root (z : ℂ) : ‖Beta.sq z‖ = Real.sqrt ‖z ^ 2 - 1‖ := by
  rw [← sq_sq z, norm_pow, Real.sqrt_sq (norm_nonneg _)]

/-- The root is continuous at either endpoint even though one principal factor has a cut there. -/
theorem sq_continuousAt_end {e : ℂ} (he : e ^ 2 = 1) : ContinuousAt Beta.sq e := by
  have heq := sq_sq e
  rw [he, sub_self] at heq
  have hsqe : Beta.sq e = 0 := eq_zero_of_pow_eq_zero heq
  change Tendsto Beta.sq (𝓝 e) (𝓝 (Beta.sq e))
  rw [hsqe, tendsto_zero_iff_norm_tendsto_zero]
  have hc : Continuous (fun z : ℂ => Real.sqrt ‖z ^ 2 - 1‖) := by fun_prop
  have ht : Tendsto (fun z : ℂ => Real.sqrt ‖z ^ 2 - 1‖) (𝓝 e) (𝓝 0) := by
    simpa only [he, sub_self, norm_zero, Real.sqrt_zero] using hc.tendsto e
  simpa only [← norm_sq_root] using ht

theorem z₂_continuousAt_neg_one : ContinuousAt Beta.z₂ (-1) :=
  continuousAt_id.add (sq_continuousAt_end (by norm_num))

/-- The physical spectator root has at most inverse-square-root growth at minus one. -/
theorem sq_inverse_order : ∃ A > (0 : ℝ), ∀ᶠ z in 𝓝 (-1 : ℂ),
    ‖(Beta.sq z)⁻¹‖ ≤ A * ‖z + 1‖ ^ (-1 / 2 : ℝ) := by
  let b : ℂ → ℝ := fun z => (‖z - 1‖ ^ (1 / 2 : ℝ))⁻¹
  have hc : ContinuousAt b (-1) := by
    dsimp [b]
    fun_prop (disch := norm_num)
  let A := b (-1) + 1
  have hb : 0 ≤ b (-1) := by dsimp [b]; positivity
  have hA : 0 < A := by dsimp [A]; linarith
  have he : ∀ᶠ z in 𝓝 (-1 : ℂ), b z ≤ A :=
    (hc.tendsto.eventually (gt_mem_nhds (show b (-1) < A by dsimp [A]; linarith))).mono fun _ hz => hz.le
  refine ⟨A, hA, ?_⟩
  filter_upwards [he] with z hz
  have hn : ‖(Beta.sq z)⁻¹‖ = b z * ‖z + 1‖ ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (norm_nonneg _)]
    simp only [Beta.sq, norm_inv, norm_mul, b]
    rw [show ‖(z - 1) ^ (1 / 2 : ℂ)‖ = ‖z - 1‖ ^ (1 / 2 : ℝ) by
      simpa using Complex.norm_cpow_real (z - 1) (1 / 2 : ℝ)]
    rw [show ‖(z + 1) ^ (1 / 2 : ℂ)‖ = ‖z + 1‖ ^ (1 / 2 : ℝ) by
      simpa using Complex.norm_cpow_real (z + 1) (1 / 2 : ℝ)]
    simp [mul_inv_rev, mul_comm]
  rw [hn]
  exact mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg (norm_nonneg _) _)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

