module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Geometry
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Growth

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set

/-- Squaring a power bound and multiplying by a complementary power removes the
singularity exactly. -/
theorem norm_sq_mul_le_of_orders {g P : ℂ} {C D r a b : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 < r)
    (hg : ‖g‖ ≤ C * r ^ a) (hP : ‖P‖ ≤ D * r ^ b)
    (hab : a * 2 + b = 0) : ‖g ^ 2 * P‖ ≤ C ^ 2 * D := by
  have hpow : (r ^ a) ^ (2 : ℕ) * r ^ b = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    rw [show a * (2 : ℕ) + b = 0 by simpa using hab, Real.rpow_zero]
  calc
    ‖g ^ 2 * P‖ = ‖g‖ ^ 2 * ‖P‖ := by rw [norm_mul, norm_pow]
    _ ≤ (C * r ^ a) ^ 2 * (D * r ^ b) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hg 2) hP (norm_nonneg _) (sq_nonneg _)
    _ = C ^ 2 * D * ((r ^ a) ^ 2 * r ^ b) := by ring
    _ = C ^ 2 * D := by rw [hpow, mul_one]

/-- An analytic function vanishing at the centre is bounded by a constant times
the distance from the centre. -/
theorem analyticAt_eventually_norm_le_mul_norm_sub {P : ℂ → ℂ} {p : ℂ}
    (hP : AnalyticAt ℂ P p) (hP0 : P p = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ z in 𝓝 p, ‖P z‖ ≤ D * ‖z - p‖ := by
  let D := ‖deriv P p‖ + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hc : ContinuousAt (fun z => ‖dslope P p z‖) p :=
    (continuousAt_dslope_same.mpr hP.differentiableAt).norm
  have hh : ∀ᶠ z in 𝓝 p, ‖dslope P p z‖ < D := by
    have hh : ∀ᶠ t : ℝ in 𝓝 ‖dslope P p p‖, t < D := by
      simpa only [dslope_same, D] using (eventually_lt_nhds (lt_add_one ‖deriv P p‖))
    exact hc.eventually hh
  refine ⟨D, hD, ?_⟩
  filter_upwards [hh] with z hz
  have heq : (z - p) * dslope P p z = P z := by
    simpa only [smul_eq_mul, hP0, sub_zero] using sub_smul_dslope P p z
  rw [← heq, norm_mul, mul_comm D]
  exact mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)

/-- A fixed monic polynomial of degree six has a uniform degree-six bound outside
the unit disc. -/
theorem endPolynomial_norm_le (e : Ends) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖endPolynomial e z‖ ≤ D * ‖z‖ ^ (6 : ℕ) := by
  let D := ∏ j : Fin 6, (1 + ‖simpleEnds e j‖)
  refine ⟨D, Finset.prod_nonneg (fun _ _ => by positivity), fun z hz => ?_⟩
  calc
    ‖endPolynomial e z‖ = ∏ j : Fin 6, ‖z - simpleEnds e j‖ := norm_prod _ _
    _ ≤ ∏ j : Fin 6, (1 + ‖simpleEnds e j‖) * ‖z‖ := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      have hh := mul_le_mul_of_nonneg_left hz (norm_nonneg (simpleEnds e j))
      calc
        ‖z - simpleEnds e j‖ ≤ ‖z‖ + ‖simpleEnds e j‖ := norm_sub_le _ _
        _ ≤ (1 + ‖simpleEnds e j‖) * ‖z‖ := by nlinarith
    _ = D * ‖z‖ ^ (6 : ℕ) := by simp [Finset.prod_mul_distrib, D]

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero

