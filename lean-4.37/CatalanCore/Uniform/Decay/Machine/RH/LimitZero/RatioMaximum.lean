module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.MixedConstancy
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.ProductConstancy
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Weights

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set

/-- Some component ratio is constant on the upper half-plane. -/
theorem exists_constant_ratio_above (e : Ends) (v : ℤ)
    (w w' : Fin 9 → Fin 4 → ℂ → ℂ) (f f' : Fin 4 → ℂ → ℂ)
    (u : Fin 9 → Fin 4 → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hprod : ∀ I, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ e.interval I, ∏ k, w I k x = c)
    (hu : ∀ I k, ‖u I k‖ = 1) (hw' : ∀ I k z, w' I k z = u I k * w I k z)
    (hf : e.LimitRow v w f) (hf' : e.LimitRow v w' f')
    (h0' : ∃ z k, z.im ≠ 0 ∧ f' k z ≠ 0) :
    ∃ k a, ∀ z : ℂ, 0 < z.im → f k z = a * f' k z := by
  classical
  obtain ⟨hw1, hprod1⟩ := weights_unit_mul e w w' u hw hprod hu hw'
  have hn := component_ne_zero e v w' f' hw1 hprod1 hf' h0'
  have hP := normalizedProduct_norm_const e v w' f' hw1 hprod1 hf'
  have hM := normalizedMixed_norm_const e v w w' f f' u hw hprod hu hw' hf hf'
  let r : Fin 4 → ℂ → ℂ := fun k z => f k z / f' k z
  let C := ‖normalizedProduct e f' Complex.I‖
  have hC : 0 < C := by
    apply norm_pos_iff.mpr
    exact mul_ne_zero (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr (fun k _ => hn k _ (by simp))))
      (endPolynomial_ne_zero_of_nonreal e (by simp))
  have hcoord (k : Fin 4) (z : ℂ) (hz : z.im ≠ 0) :
      ‖normalizedMixed e f f' z k‖ = ‖r k z‖ ^ 2 * C := by
    rw [normalizedMixed_eq_ratio e f f' k z (hn k z hz), norm_mul, norm_pow,
      hP z hz Complex.I (by simp)]
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 4 => ‖r j Complex.I‖) Finset.univ_nonempty
  have hMI : ‖normalizedMixed e f f' Complex.I‖ ≤ ‖r k Complex.I‖ ^ 2 * C := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (sq_nonneg _) hC.le)).mpr
    intro j
    rw [hcoord j Complex.I (by simp)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hk j (Finset.mem_univ j)) 2) hC.le
  have hmax (j : Fin 4) (z : ℂ) (hz : z.im ≠ 0) : ‖r j z‖ ≤ ‖r k Complex.I‖ := by
    have hh : ‖r j z‖ ^ 2 * C ≤ ‖r k Complex.I‖ ^ 2 * C := by
      calc
        _ = ‖normalizedMixed e f f' z j‖ := (hcoord j z hz).symm
        _ ≤ ‖normalizedMixed e f f' z‖ := norm_le_pi_norm _ j
        _ = ‖normalizedMixed e f f' Complex.I‖ := hM z hz Complex.I (by simp)
        _ ≤ _ := hMI
    have hs := (mul_le_mul_iff_left₀ hC).mp hh
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  have hrd : DifferentiableOn ℂ (r k) {z | 0 < z.im} := by
    exact ((hf.holo k).mono (fun _ hz => ne_of_gt hz)).div
      ((hf'.holo k).mono (fun _ hz => ne_of_gt hz)) (fun z hz => hn k z (ne_of_gt hz))
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected (isOpen_lt continuous_const Complex.continuous_im)
    hrd (show Complex.I ∈ {z : ℂ | 0 < z.im} by simp)
    (fun z hz => hmax k z (ne_of_gt hz))
  refine ⟨k, r k Complex.I, fun z hz => ?_⟩
  have hh : f k z / f' k z = r k Complex.I := heq hz
  exact (div_eq_iff (hn k z (ne_of_gt hz))).mp hh

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero
