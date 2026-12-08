module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Sound.Piece
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.CurveIntegral
open MeasureTheory Set

private theorem end_majorant {s t : ℝ} (hs : s < 1) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    (t * (1 - t)) ^ (-s) ≤ 2 * t ^ (-s) := by
  have hz : 0 < 1 - t := by linarith
  have hpow : (1 - t) ^ (-s) ≤ 2 := calc
    _ ≤ (1 - t) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hz (by linarith) (by linarith)
    _ = (1 - t)⁻¹ := Real.rpow_neg_one _
    _ ≤ 2 := by rw [inv_eq_one_div]; exact (div_le_iff₀ hz).2 (by linarith)
  rw [Real.mul_rpow ht.le hz.le]
  nlinarith [Real.rpow_nonneg ht.le (-s)]

private theorem endpoint_bound {f : ℝ → ℂ} {b s K : ℝ} (hb : 0 < b) (hs : s < 1)
    (hc : ContinuousOn f (Ioo 0 b)) (hbound : ∀ t ∈ Ioo (0 : ℝ) b, ‖f t‖ ≤ K * t ^ (-s)) :
    IntervalIntegrable f volume 0 b ∧ ‖∫ t in 0..b, f t‖ ≤ K * b ^ (1 - s) / (1 - s) := by
  have hr : IntegrableOn (fun t : ℝ => K * t ^ (-s)) (Ioo 0 b) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hb).2 (by linarith)).const_mul K
  have hf : IntegrableOn f (Ioo 0 b) := hr.mono'
    (hc.aestronglyMeasurable measurableSet_Ioo) ((ae_restrict_mem measurableSet_Ioo).mono hbound)
  have hfi : IntervalIntegrable f volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).2 hf
  refine ⟨hfi, ?_⟩
  rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
  calc
    _ ≤ ∫ t in Ioo (0 : ℝ) b, K * t ^ (-s) :=
      MeasureTheory.norm_integral_le_of_norm_le hr ((ae_restrict_mem measurableSet_Ioo).mono hbound)
    _ = K * b ^ (1 - s) / (1 - s) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
      have hn : -s + 1 ≠ 0 := by linarith
      rw [Real.zero_rpow hn]
      rw [show -s + 1 = 1 - s by ring]
      ring

private theorem left_bound {f : ℝ → ℂ} {b s C : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hs : s < 1) (hC : 0 ≤ C) (hc : ContinuousOn f (Ioo 0 1))
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, ‖f t‖ ≤ C * (t * (1 - t)) ^ (-s)) :
    IntervalIntegrable f volume 0 b ∧ ‖∫ t in 0..b, f t‖ ≤ 2 * C * b ^ (1 - s) / (1 - s) := by
  apply endpoint_bound hb hs (hc.mono (by intro t ht; constructor <;> linarith [ht.1, ht.2]))
  intro t ht
  calc
    _ ≤ C * (t * (1 - t)) ^ (-s) := hbound t ⟨ht.1, by linarith [ht.2]⟩
    _ ≤ C * (2 * t ^ (-s)) := mul_le_mul_of_nonneg_left (end_majorant hs ht.1 (by linarith [ht.2])) hC
    _ = 2 * C * t ^ (-s) := by ring

private theorem reflected_cont {f : ℝ → ℂ} (hc : ContinuousOn f (Ioo (0 : ℝ) 1)) :
    ContinuousOn (fun t => f (1 - t)) (Ioo (0 : ℝ) 1) := by
  apply hc.comp (continuous_const.sub continuous_id).continuousOn
  intro t ht
  change 0 < 1 - t ∧ 1 - t < 1
  constructor <;> linarith [ht.1, ht.2]

private theorem two_ends {f : ℝ → ℂ} {s C η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (hs : s < 1) (hC : 0 ≤ C) (hc : ContinuousOn f (Ioo 0 1))
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, ‖f t‖ ≤ C * (t * (1 - t)) ^ (-s)) :
    ‖(∫ t in (0 : ℝ)..1, f t) - ∫ t in η..(1 - η), f t‖ ≤
      4 * C * η ^ (1 - s) / (1 - s) := by
  have href : ∀ t ∈ Ioo (0 : ℝ) 1, ‖f (1 - t)‖ ≤ C * (t * (1 - t)) ^ (-s) := by
    intro t ht
    simpa [sub_sub_cancel, mul_comm] using hbound (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hl := left_bound hη hη' hs hC hc hbound
  have hr := left_bound hη hη' hs hC (reflected_cont hc) href
  have hlhalf := left_bound (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl hs hC hc hbound
  have hrhalf := left_bound (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl hs hC (reflected_cont hc) href
  have hir : IntervalIntegrable f volume (1 - η) 1 := by
    have hh := (hr.1.comp_sub_left 1).symm
    simpa only [sub_zero, sub_sub_cancel] using hh
  have hirhalf : IntervalIntegrable f volume (1 / 2) 1 := by
    have hh := (hrhalf.1.comp_sub_left 1).symm
    norm_num at hh ⊢
    exact hh
  have hall := hlhalf.1.trans hirhalf
  have hmid : IntervalIntegrable f volume η (1 - η) := hall.mono_set (by
    apply uIcc_subset_uIcc <;> rw [uIcc_of_le zero_le_one] <;> constructor <;> linarith)
  have heq : (∫ t in (0 : ℝ)..1, f t) - ∫ t in η..(1 - η), f t =
      (∫ t in 0..η, f t) + ∫ t in (1 - η)..1, f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hl.1 (hmid.trans hir),
      ← intervalIntegral.integral_add_adjacent_intervals hmid hir]
    abel
  rw [heq]
  have hrnorm : ‖∫ t in (1 - η)..1, f t‖ ≤ 2 * C * η ^ (1 - s) / (1 - s) := by
    simpa only [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero] using hr.2
  exact (norm_add_le _ _).trans ((add_le_add hl.2 hrnorm).trans_eq (by ring))

theorem norm_ends_proof {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {y : ℝ → ℂ}
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hy : A.IsBranch x y) (hb : A.Bounded x y) :
    ‖(∫ t in Ioo (0 : ℝ) 1, A.integrand x y t) - ∫ t in η..(1 - η), A.integrand x y t‖ ≤
      4 * A.C * η ^ (1 - (A.s : ℝ)) / (1 - A.s) := by
  have hs : (A.s : ℝ) < 1 := by exact_mod_cast hb.1
  have hC : (0 : ℝ) ≤ A.C := by
    have h := hb.2 (1 / 2) (by constructor <;> norm_num)
    have hp : 0 < ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ (-(A.s : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    nlinarith [norm_nonneg (A.integrand x y (1 / 2))]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact two_ends hη hη' hs hC (integrand_continuousOn hy) hb.2

end CatalanCore.Uniform.Decay.Machine.CurveIntegral



