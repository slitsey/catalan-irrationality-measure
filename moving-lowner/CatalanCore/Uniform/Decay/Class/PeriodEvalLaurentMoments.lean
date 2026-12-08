module

public import CatalanCore.Uniform.Decay.Class.PeriodEvalMoments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign.PeriodEval

open scoped Interval BigOperators

noncomputable def chordParameter (θ : ℝ) : ℝ := (1 + Real.cos θ)/2

theorem betaHalfHalf_weight {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    betaLegWeight (1/2) (1/2) t = (((Real.sqrt (t*(1-t)))⁻¹ : ℝ) : ℂ) := by
  have hp : 0 ≤ 1-t := sub_nonneg.mpr h₁
  unfold betaLegWeight
  have hL : (t : ℂ)^(((1/2 : ℚ) : ℂ)-1) = ((t^(-(1/2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow h₀]
    push_cast
    congr 1
    ring
  have hR : (1-(t : ℂ))^(((1/2 : ℚ) : ℂ)-1) = (((1-t)^(-(1/2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hp]
    push_cast
    congr 1
    ring
  rw [hL, hR, ← Complex.ofReal_mul, Real.rpow_neg h₀, Real.rpow_neg hp,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul h₀, mul_inv_rev, mul_comm]

/-- The unpartitioned substitution for a chord with two simple branch endpoints. -/
theorem chord_beta_to_angle (f : ℝ → ℂ) :
    (∫ t in (0 : ℝ)..1, betaLegWeight (1/2) (1/2) t * f t) =
      ∫ θ in (0 : ℝ)..Real.pi, f (chordParameter θ) := by
  let s (t : ℝ) := Real.arccos (2*t-1)
  let ds (t : ℝ) := -(Real.sqrt (t*(1-t)))⁻¹
  let g (θ : ℝ) := f (chordParameter θ)
  have hc : ContinuousOn s [[(0 : ℝ), 1]] := by unfold s; fun_prop
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1)) :
      HasDerivAt s (ds t) t := by
    have ht' : 0 < t ∧ t < 1 := by simpa using ht
    have hf := (hasDerivAt_id t).const_mul (2 : ℝ) |>.sub_const 1
    have h := (Real.hasDerivAt_arccos (show 2*t-1 ≠ -1 by linarith)
      (show 2*t-1 ≠ 1 by linarith)).comp t hf
    have he : Real.sqrt (1-(2*t-1)^2) = 2*Real.sqrt (t*(1-t)) := by
      have hfour : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show 1-(2*t-1)^2 = 4*(t*(1-t)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hfour]
    change HasDerivAt s (-(1 / Real.sqrt (1-(2*t-1)^2)) * (2*1)) t at h
    have hEq : -(1 / Real.sqrt (1-(2*t-1)^2)) * (2*1) = ds t := by
      dsimp [ds]
      rw [he, one_div, mul_inv_rev]
      ring
    rw [hEq] at h
    exact h
  have hsgn (t : ℝ) (_ : t ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1)) : ds t ≤ 0 :=
    neg_nonpos.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (g := g) hc hd hsgn
  have hs₀ : s 0 = Real.pi := by simp [s]
  have hs₁ : s 1 = 0 := by norm_num [s]
  rw [hs₀, hs₁, intervalIntegral.integral_symm 0 Real.pi] at h
  have hsign : (∫ t in (0 : ℝ)..1, ds t • (g ∘ s) t) =
      -(∫ t in (0 : ℝ)..1, betaLegWeight (1/2) (1/2) t * f t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    have ht' : 0 < t ∧ t < 1 := by simpa [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    have hparam : chordParameter (s t) = t := by
      change (1 + Real.cos (Real.arccos (2*t-1)))/2 = t
      rw [Real.cos_arccos (by linarith) (by linarith)]
      ring
    change ds t • g (s t) = -(betaLegWeight (1/2) (1/2) t * f t)
    rw [show g (s t) = f t by simp [g, hparam],
      betaHalfHalf_weight ht'.1.le ht'.2.le, Complex.real_smul]
    simp [ds]
  rw [hsign] at h
  exact neg_injective h

/-- The zeroth cosine mode has mass π and every other integer mode has zero mass. -/
theorem chord_cosine_mode (k : ℤ) :
    (∫ θ in (0 : ℝ)..Real.pi, ((Real.cos ((k : ℝ)*θ)) : ℂ)) =
      if k = 0 then (Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hn : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [if_neg hk, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_mul_left _ hn, integral_cos]
    simp [Real.sin_int_mul_pi]

/-- A leg with one square-root endpoint has the same angular coordinate with the
additional half-angle weight. -/
theorem ray_beta_to_angle (f : ℝ → ℂ) :
    (∫ t in (0 : ℝ)..1, betaLegWeight (1/2) 1 t * f t) =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.sin (θ/2) : ℂ) * f (chordParameter θ) := by
  have ht : (∫ t in (0 : ℝ)..1, betaLegWeight (1/2) 1 t * f t) =
      ∫ t in (0 : ℝ)..1, betaLegWeight (1/2) (1/2) t * ((Real.sqrt (1-t) : ℂ)*f t) := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    have ht' : 0 < t ∧ t < 1 := by simpa [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    have hb : betaLegWeight (1/2) 1 t = (((Real.sqrt t)⁻¹ : ℝ) : ℂ) := by
      unfold betaLegWeight
      have hL : (t : ℂ)^(((1/2 : ℚ) : ℂ)-1) = ((t^(-(1/2 : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow ht'.1.le]
        push_cast
        congr 1
        ring
      rw [hL, Real.rpow_neg ht'.1.le, ← Real.sqrt_eq_rpow]
      norm_num
    change betaLegWeight (1/2) 1 t * f t =
      betaLegWeight (1/2) (1/2) t * ((Real.sqrt (1-t) : ℂ)*f t)
    rw [hb, betaHalfHalf_weight ht'.1.le ht'.2.le, ← mul_assoc, ← Complex.ofReal_mul,
      Real.sqrt_mul ht'.1.le, mul_inv_rev]
    have hpos : 0 < Real.sqrt (1-t) := Real.sqrt_pos.2 (sub_pos.2 ht'.2)
    have hcancel : (Real.sqrt (1-t))⁻¹ * (Real.sqrt t)⁻¹ * Real.sqrt (1-t) =
        (Real.sqrt t)⁻¹ := by
      rw [mul_comm (Real.sqrt (1-t))⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    rw [hcancel]
  rw [ht, chord_beta_to_angle]
  apply intervalIntegral.integral_congr
  intro θ hθ
  have hθ' : 0 ≤ θ ∧ θ ≤ Real.pi := by
    simpa [Set.uIcc_of_le Real.pi_nonneg] using hθ
  have he : Real.sqrt (1-chordParameter θ) = Real.sin (θ/2) := by
    rw [Real.sin_half_eq_sqrt hθ'.1 (by linarith [hθ'.2, Real.pi_pos])]
    congr 1
    unfold chordParameter
    ring
  simp only [he]

/-- Exact half-angle moments for the cosine modes of a single-endpoint leg. -/
theorem ray_cosine_mode (k : ℤ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin (θ/2) * Real.cos ((k : ℝ)*θ)) =
      2/(1-4*(k : ℝ)^2) := by
  have hkp : (1/2 : ℝ)+(k : ℝ) ≠ 0 := by
    intro he
    have hi : (2*k : ℤ) = -1 := by exact_mod_cast (show (2 : ℝ)*(k : ℝ) = -1 by linarith)
    omega
  have hkm : (1/2 : ℝ)-(k : ℝ) ≠ 0 := by
    intro he
    have hi : (2*k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ)*(k : ℝ) = 1 by linarith)
    omega
  have hcos (j : ℤ) : Real.cos (((1/2 : ℝ)+(j : ℝ))*Real.pi) = 0 := by
    rw [show (((1/2 : ℝ)+(j : ℝ))*Real.pi) = Real.pi/2+(j : ℝ)*Real.pi by ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_int_mul_pi]
    ring
  have hm : Real.cos (((1/2 : ℝ)-(k : ℝ))*Real.pi) = 0 := by
    simpa only [Int.cast_neg, sub_eq_add_neg] using hcos (-k)
  have hp := hcos k
  have hsin (a : ℝ) (ha : a ≠ 0) (hc : Real.cos (a*Real.pi) = 0) :
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin (a*θ)) = 1/a := by
    rw [intervalIntegral.integral_comp_mul_left _ ha, integral_sin, mul_zero, Real.cos_zero, hc, sub_zero]
    simp [one_div]
  have he : (fun θ : ℝ ↦ 2*(Real.sin (θ/2)*Real.cos ((k : ℝ)*θ))) = fun θ ↦
      Real.sin (((1/2 : ℝ)-(k : ℝ))*θ) + Real.sin (((1/2 : ℝ)+(k : ℝ))*θ) := by
    funext θ
    simp only [← mul_assoc, Real.two_mul_sin_mul_cos]
    congr 1 <;> congr 1 <;> ring
  have hi := congrArg (fun g : ℝ → ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, g θ) he
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    hsin _ hkm hm, hsin _ hkp hp] at hi
  · calc
      _ = (1/((1/2 : ℝ)-(k : ℝ)) + 1/((1/2 : ℝ)+(k : ℝ)))/2 := by linarith only [hi]
      _ = _ := by
        have hfrac (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (hs : u+v=1) :
            ((1/u)+(1/v))/2 = 2/(4*u*v) := by
          rw [div_add_div _ _ hu hv, one_mul, mul_one, add_comm v u, hs]
          field_simp [hu, hv] <;> ring
        rw [show 1-4*(k : ℝ)^2 = 4*((1/2 : ℝ)-(k : ℝ))*((1/2 : ℝ)+(k : ℝ)) by ring]
        exact hfrac _ _ hkm hkp (by ring)
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

end CatalanCore.Uniform.Decay.CurveSign.PeriodEval
