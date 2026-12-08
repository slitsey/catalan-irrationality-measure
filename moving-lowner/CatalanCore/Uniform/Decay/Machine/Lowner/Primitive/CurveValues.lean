module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Branches

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

open MeasureTheory Set

 theorem logarithm_real_integral (h : ℝ) (hh : 0 < h) :
    (∫ t in (0 : ℝ)..1, (h-1)/(1+(h-1)*t)) = Real.log h := by
  calc
    _ = (h-1)*(∫ t in (0 : ℝ)..1, 1/(1+(h-1)*t)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      ring
    _ = ∫ u in (1 : ℝ)..h, 1/u := by
      have hsub := intervalIntegral.mul_integral_comp_add_mul
        (f := fun u : ℝ => 1/u) (a := 0) (b := 1) (h-1) 1
      have h0 : 1+(h-1)*0=1 := by ring
      have h1 : 1+(h-1)*1=h := by ring
      simpa only [h0,h1] using hsub
    _ = Real.log h := by
      simpa only [div_one] using integral_one_div_of_pos (by norm_num : (0 : ℝ)<1) hh

 theorem logarithmIntegral_interval_value (C : ℚ) (p : Fin 1 → ℝ) (hp : 0 < p 0) :
    (∫ t in (0 : ℝ)..1, (logarithmIntegral C).integrand p (fun _ => 0) t) = (Real.log (p 0) : ℂ) := by
  simp_rw [logarithmIntegral_integrand]
  rw [intervalIntegral.integral_ofReal,logarithm_real_integral (p 0) hp]

 theorem logarithmIntegral_value (C : ℚ) (p : Fin 1 → ℝ) (hp : 0 < p 0) :
    (∫ t in Ioo (0 : ℝ) 1, (logarithmIntegral C).integrand p (fun _ => 0) t).re = Real.log (p 0) := by
  have he : (∫ t in Ioo (0 : ℝ) 1, (logarithmIntegral C).integrand p (fun _ => 0) t) =
      ∫ t in (0 : ℝ)..1, (logarithmIntegral C).integrand p (fun _ => 0) t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ)≤1),integral_Ioc_eq_integral_Ioo]
  have hv := he.trans (logarithmIntegral_interval_value C p hp)
  simpa only [Complex.ofReal_re] using congrArg Complex.re hv

 theorem algebraic_real_integral (p : Fin 5 → ℝ) :
    (∫ t in (0 : ℝ)..1,
      (p 4-p 3)*(p 3+(p 4-p 3)*t-p 2)/R (p 0) (p 1) (p 3+(p 4-p 3)*t)) =
      ∫ u in p 3..p 4, (u-p 2)/R (p 0) (p 1) u := by
  calc
    _ = (p 4-p 3)*(∫ t in (0 : ℝ)..1,
        (p 3+(p 4-p 3)*t-p 2)/R (p 0) (p 1) (p 3+(p 4-p 3)*t)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      ring
    _ = _ := by
      have hsub := intervalIntegral.mul_integral_comp_add_mul
        (f := fun u : ℝ => (u-p 2)/R (p 0) (p 1) u) (a := 0) (b := 1) (p 4-p 3) (p 3)
      have h0 : p 3+(p 4-p 3)*0=p 3 := by ring
      have h1 : p 3+(p 4-p 3)*1=p 4 := by ring
      simpa only [h0,h1] using hsub

 theorem algebraicIntegral_interval_value (C : ℚ) (p : Fin 5 → ℝ) :
    (∫ t in (0 : ℝ)..1, (algebraicIntegral C).integrand p (algebraicBranch p) t) =
      Complex.ofReal (∫ u in p 3..p 4, (u-p 2)/R (p 0) (p 1) u) := by
  simp_rw [algebraicIntegral_integrand]
  rw [intervalIntegral.integral_ofReal,algebraic_real_integral]

 theorem algebraicIntegral_value (C : ℚ) (p : Fin 5 → ℝ) :
    (∫ t in Ioo (0 : ℝ) 1, (algebraicIntegral C).integrand p (algebraicBranch p) t).re =
      ∫ u in p 3..p 4, (u-p 2)/R (p 0) (p 1) u := by
  have he : (∫ t in Ioo (0 : ℝ) 1, (algebraicIntegral C).integrand p (algebraicBranch p) t) =
      ∫ t in (0 : ℝ)..1, (algebraicIntegral C).integrand p (algebraicBranch p) t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ)≤1),integral_Ioc_eq_integral_Ioo]
  have hv := he.trans (algebraicIntegral_interval_value C p)
  simpa only [Complex.ofReal_re] using congrArg Complex.re hv

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive


