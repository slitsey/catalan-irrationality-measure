module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Matching
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Collars

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology
open scoped Matrix.Norms.Operator

/-- The exact normalized edge block converges uniformly when the unopened phase has a positive margin. -/
theorem normalizedBlock_uniform {α : Type*} (s : ℕ → α → ℂ) (opened : α → Bool)
    {c : ℝ} (hc : 0 < c) (hs : ∀ n ≥ 1, ∀ a, s n a ≠ 0)
    (hphase : ∀ n ≥ 1, ∀ a, opened a = false → c * n ≤ (s n a).re)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a, ‖normalizedBlock (opened a) (s n a) - matchingConstant‖ ≤ ε := by
  have ht : Tendsto (fun n : ℕ => (4 * c) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hlim : Tendsto (fun n : ℕ => (‖matchingError‖ / 2) * Real.exp (-(4 * c * (n : ℝ))))
      atTop (𝓝 0) := by simpa using he.const_mul (‖matchingError‖ / 2)
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with n hn hn1
  intro a
  cases hopen : opened a
  · have hph : -4 * (s n a).re ≤ -(4 * c * (n : ℝ)) := by nlinarith [hphase n hn1 a hopen]
    calc
      _ ≤ (‖matchingError‖ / 2) * Real.exp (-4 * (s n a).re) := normalizedBlock_norm_error (hs n hn1 a) _
      _ ≤ (‖matchingError‖ / 2) * Real.exp (-(4 * c * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hph) (by positivity)
      _ ≤ ε := hn.le
  · simp only [normalizedBlock_eq (hs n hn1 a), hopen, ite_true, add_zero, sub_self, norm_zero]
    exact hε.le

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
