module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex

/-- Exponentiating the logarithmic derivative along an arc requires only the
one-dimensional fundamental theorem of calculus. -/
theorem exp_integral_log_derivative {γ v : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) {z : ℂ}
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (v t) t)
    (hv : ∀ t ∈ Icc 0 T, ContinuousAt v t)
    (hne : ∀ t ∈ Icc 0 T, γ t ≠ z)
    (hm : ∀ t ∈ Icc 0 T, StronglyMeasurableAtFilter (fun t => v t / (γ t - z)) (𝓝 t) volume) :
    Complex.exp (∫ t in (0 : ℝ)..T, v t / (γ t - z)) = (γ T - z) / (γ 0 - z) := by
  let k : ℝ → ℂ := fun t => v t / (γ t - z)
  let A : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, k s
  let H : ℝ → ℂ := fun t => Complex.exp (-A t) * (γ t - z)
  have hkc : ∀ t ∈ Icc 0 T, ContinuousAt k t := fun t ht =>
    (hv t ht).div ((hγ t ht).continuousAt.sub_const z) (sub_ne_zero.mpr (hne t ht))
  have hk : ContinuousOn k (Icc 0 T) := fun t ht => (hkc t ht).continuousWithinAt
  have hA : ∀ t ∈ Icc 0 T, HasDerivAt A (k t) t := by
    intro t ht
    exact intervalIntegral.integral_hasDerivAt_right
      ((hk.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
      (hm t ht) (hkc t ht)
  have hH : ∀ t ∈ Icc 0 T, HasDerivAt H 0 t := by
    intro t ht
    have hd := ((hA t ht).neg.cexp).mul ((hγ t ht).sub_const z)
    convert hd using 1
    dsimp [k]
    field_simp [sub_ne_zero.mpr (hne t ht)]
    <;> ring
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hH t ht).hasDerivWithinAt)
    (fun t ht => by simp : ∀ t ∈ Icc 0 T, ‖(0 : ℂ)‖ ≤ (0 : ℝ))
    (convex_Icc 0 T) (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
  have he : H T = H 0 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hh) (norm_nonneg _)))
  have hz0 : γ 0 - z ≠ 0 := sub_ne_zero.mpr (hne 0 (left_mem_Icc.mpr hT))
  dsimp [H, A] at he
  simp only [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, one_mul, Complex.exp_neg] at he
  apply (eq_div_iff hz0).mpr
  field_simp [Complex.exp_ne_zero] at he
  linear_combination -he

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.exp_integral_log_derivative
