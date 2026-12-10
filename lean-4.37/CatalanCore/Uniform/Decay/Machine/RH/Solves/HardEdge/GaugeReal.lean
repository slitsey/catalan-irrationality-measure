module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.GaugeNormalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- The chosen constant left matrix makes the analytic gauge real under reflection. -/
theorem CurveData.gauge_reflection {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) :
    ∀ᶠ z in 𝓝 (-1 : ℂ), ∀ j : ℕ, ∀ r a,
      X.gauge (P.n0*j : ℝ) (leftConstant C j) (star z) r a =
        star (X.gauge (P.n0*j : ℝ) (leftConstant C j) z r a) := by
  filter_upwards [X.phase_reflection] with z hz
  intro j
  let σ : ℂ := (-1 : ℂ) ^ (Beta.nominal P j).g
  have hk : gapPhase C j ≠ 0 := Complex.exp_ne_zero _
  have h0real : star (σ * (gapPhase C j)⁻¹ * Complex.exp ((P.n0*j : ℝ) * X.regularPhase (-1))) =
      σ * (gapPhase C j)⁻¹ * Complex.exp ((P.n0*j : ℝ) * X.regularPhase (-1)) := by
    rw [X.regularPhase_center, center_active_exponential]
    have he : σ * (gapPhase C j)⁻¹ *
        ((Real.exp ((P.n0*j : ℝ) * (C.g 0 (-1)).re) : ℂ) * gapPhase C j) =
        σ * (Real.exp ((P.n0*j : ℝ) * (C.g 0 (-1)).re) : ℂ) := by field_simp
    rw [he, star_mul']
    simp only [σ, star_zpow₀, star_neg, star_one, Complex.star_def, Complex.conj_ofReal]
  have h1real : star (σ * Complex.exp ((P.n0*j : ℝ) * X.S₁ (-1))) =
      σ * Complex.exp ((P.n0*j : ℝ) * X.S₁ (-1)) := by
    rw [star_mul', exp_real_of_im_zero (P.n0*j : ℝ) X.spectator_center_imaginary.1]
    simp only [σ, star_zpow₀, star_neg, star_one, Complex.star_def, Complex.conj_ofReal]
  have h3real : star (Complex.exp ((P.n0*j : ℝ) * X.S₃ (-1))) =
      Complex.exp ((P.n0*j : ℝ) * X.S₃ (-1)) := by
    simpa only [Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast] using
      exp_real_of_im_neg_pi (P.n0*j) X.spectator_center_imaginary.2
  have h0 := exponential_reflection (P.n0*j : ℝ) (σ * (gapPhase C j)⁻¹)
    (X.regularPhase (star z)) (X.regularPhase z) (X.regularPhase (-1)) hz.1 h0real
  have h1 := exponential_reflection (P.n0*j : ℝ) σ (X.S₁ (star z)) (X.S₁ z) (X.S₁ (-1)) hz.2.1 h1real
  have h3 := exponential_reflection (P.n0*j : ℝ) 1 (X.S₃ (star z)) (X.S₃ z) (X.S₃ (-1)) hz.2.2 (by simpa using h3real)
  intro r a
  fin_cases r <;> fin_cases a <;>
    simp [CurveData.gauge, leftConstant, phaseGauge, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals first
    | simpa [regularPhase, σ, star_mul'] using h0
    | simpa [σ, star_mul'] using h1
    | simpa [star_mul'] using h3

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
