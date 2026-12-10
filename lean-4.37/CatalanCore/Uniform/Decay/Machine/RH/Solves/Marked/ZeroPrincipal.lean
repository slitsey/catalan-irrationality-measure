module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroCharacters
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroGauge
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- The permutation-and-exponential zero frame has exactly the physical model characters. -/
theorem zero_principal_factor {P : Parameters} (C : Curve P) (G : Fin 4 → ℂ → ℂ)
    (j : ℕ) (z : ℂ)
    (hUp : 0 ≤ z.im → ∀ a, C.g a z = G a z)
    (hDown : z.im < 0 → ∀ a, C.g a (star z) = G a (star z))
    (hRef : z.im < 0 → ∀ a, G a z = star (G (Ends.sheet 3 a) (star z)) + zeroReflection C a) :
    zeroGauge C G j z * zeroModel 1 z = zeroModel (gapPhase C j) z * outer C j z := by
  by_cases h : 0 ≤ z.im
  · rw [zeroGauge_eq_outer_upper C G j h (hUp h)]
    simp [zeroModel, h]
  · have hneg : z.im < 0 := lt_of_not_ge h
    have hk : gapPhase C j ≠ 0 := by simp [gapPhase, Complex.exp_ne_zero]
    have hexp (a : Fin 4) : Complex.exp (((P.n0 * j : ℝ) : ℂ) * G a z) =
        Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C (Ends.sheet 3 a) z) *
          (![gapPhase C j, gapPhase C j, (gapPhase C j)⁻¹ ^ 2, 1] : Fin 4 → ℂ) a := by
      rw [hRef hneg a, mul_add, Complex.exp_add, zero_reflection_character]
      rw [← hDown hneg (Ends.sheet 3 a)]
      simp only [phase, if_neg h]
    push_cast at hexp
    ext r a
    fin_cases r <;> fin_cases a <;>
      simp [zeroGauge, zeroModel, h, zeroLower, outer, Matrix.mul_apply, Fin.sum_univ_succ,
        hexp, Ends.sheet, Equiv.swap_apply_def, Seams.freePhase_eq_gapPhase_inv]
    all_goals field_simp [hk] <;> ring

/-- The exact principal zero normalization holds on one neighbourhood for all sizes. -/
theorem zero_principal_germ {P : Parameters} (C : Curve P) (G : Fin 4 → ℂ → ℂ)
    (hG : ∀ a, AnalyticAt ℂ (G a) 0)
    (htrace : ∀ a, ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ z.im → C.g a z = G a z) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j : ℕ,
      zeroGauge C G j z * zeroModel 1 z = zeroModel (gapPhase C j) z * outer C j z := by
  have hU : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ a : Fin 4, 0 ≤ z.im → C.g a z = G a z := by
    rw [Filter.eventually_all]
    exact htrace
  have hR : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ a : Fin 4,
      G a z = star (G (Ends.sheet 3 a) (star z)) + zeroReflection C a := by
    rw [Filter.eventually_all]
    intro a
    exact zero_phase_germ_reflection C G hG htrace a
  have hstar : Tendsto (star : ℂ → ℂ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa using continuous_star.tendsto (0 : ℂ)
  filter_upwards [hU, hstar.eventually hU, hR] with z hzU hzD hzR
  intro j
  apply zero_principal_factor C G j z
  · intro him a
    exact hzU a him
  · intro him a
    exact hzD a (by simpa only [Complex.star_def, Complex.conj_im] using neg_nonneg.mpr him.le)
  · intro _ a
    exact hzR a

theorem zero_principal_normalized_germ {P : Parameters} (C : Curve P) (G : Fin 4 → ℂ → ℂ)
    (hG : ∀ a, AnalyticAt ℂ (G a) 0)
    (htrace : ∀ a, ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ z.im → C.g a z = G a z) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j : ℕ,
      zeroGauge C G j z * zeroModel 1 z * (outer C j z)⁻¹ = zeroModel (gapPhase C j) z := by
  filter_upwards [zero_principal_germ C G hG htrace] with z hz
  intro j
  rw [hz j, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (outer_unit C j z))]
  simp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
