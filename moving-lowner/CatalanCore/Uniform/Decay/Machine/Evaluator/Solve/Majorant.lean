module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Sound.Ends

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open MeasureTheory Set

private theorem kernel_left {s t : ℝ} (hs : s < 1) (ht : 0 < t) (ht' : t ≤ 1/2) :
    (t*(1-t))^(-s) ≤ 2*t^(-s) := by
  have hz : 0 < 1-t := by linarith
  have hp : (1-t)^(-s) ≤ 2 := calc
    _ ≤ (1-t)^(-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hz (by linarith) (by linarith)
    _ = (1-t)⁻¹ := Real.rpow_neg_one _
    _ ≤ 2 := by rw [inv_eq_one_div]; exact (div_le_iff₀ hz).2 (by linarith)
  rw [Real.mul_rpow ht.le hz.le]
  nlinarith [Real.rpow_nonneg ht.le (-s)]

/-- The declared endpoint majorant is integrable for every exponent below one. -/
theorem kernel_integrable {s : ℝ} (hs : s < 1) :
    IntegrableOn (fun t : ℝ => (t*(1-t))^(-s)) (Ioo (0 : ℝ) 1) := by
  have hl : IntegrableOn (fun t : ℝ => t^(-s)) (Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
  have hli : IntervalIntegrable (fun t : ℝ => t^(-s)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hl
  have hri : IntervalIntegrable (fun t : ℝ => (1-t)^(-s)) volume 0 1 := by
    simpa only [sub_zero, sub_self] using (hli.comp_sub_left 1).symm
  have hr := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hri
  have hb := (hl.const_mul 2).add (hr.const_mul 2)
  have hc : ContinuousOn (fun t : ℝ => (t*(1-t))^(-s)) (Ioo (0 : ℝ) 1) :=
    (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).rpow_const
      (fun t ht => Or.inl (mul_pos ht.1 (sub_pos.mpr ht.2)).ne')
  apply hb.mono' (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (mul_pos ht.1 (sub_pos.mpr ht.2)).le _)]
  by_cases hh : t ≤ 1/2
  · exact (kernel_left hs ht.1 hh).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)))
  · have h0 : 0 < 1-t := sub_pos.mpr ht.2
    have h1 : 1-t ≤ 1/2 := by linarith
    have hk := kernel_left hs h0 h1
    rw [sub_sub_cancel, mul_comm (1-t) t] at hk
    exact hk.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.1.le _)))

/-- A valid CurveIntegral has its ordinary Bochner integral on the open path. -/
theorem integrand_integrable {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {Y : ℝ → ℂ}
    (hy : A.IsBranch x Y) (hb : A.Bounded x Y) : IntegrableOn (A.integrand x Y) (Ioo (0 : ℝ) 1) := by
  have hs : (A.s : ℝ) < 1 := by exact_mod_cast hb.1
  exact ((kernel_integrable hs).const_mul (A.C : ℝ)).mono'
    ((CurveIntegral.integrand_continuousOn hy).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono hb.2)

#print axioms kernel_integrable
#print axioms integrand_integrable

end CatalanCore.Uniform.Decay.Machine.SolveAux
