module

public import CatalanCore.Uniform.Content.Generic.UR.RowWClippedAffine

@[expose] public section

/-! The exact first-pole integral in the written order-one BC0 branch. -/
namespace CatalanCore.Uniform.Content.Generic.UR

open Set MeasureTheory

noncomputable section

def lownerLambdaBC0Density (θ x : ℝ) : ℝ :=
  -2+2*max 0 (min (θ*x) 1-max 0 (1-x))

theorem lownerLambdaBC0Density_continuous (θ : ℝ) :
    Continuous (lownerLambdaBC0Density θ) := by
  unfold lownerLambdaBC0Density
  exact continuous_const.add (continuous_const.mul (continuous_const.max
    (((continuous_const.mul continuous_id).min continuous_const).sub
      (continuous_const.max (continuous_const.sub continuous_id)))))

/-- The exact class integral in BC0. This identifies the reader's closed real value. -/
theorem lownerLambda_BC0_integral {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    (∫ x in (0 : ℝ)..(1/θ), lownerLambdaBC0Density θ x) =
      -(1/θ+θ/(1+θ)) := by
  let b := 1/(1+θ)
  let r := 1/θ
  have hsum : 0 < 1+θ := by positivity
  have hb : 0 ≤ b := (one_div_pos.mpr hsum).le
  have hb₁ : b ≤ 1 := (div_le_iff₀ hsum).mpr (by linarith)
  have hr : 1 ≤ r := (le_div_iff₀ hθ).mpr (by simpa using hθ₁)
  have hm {x : ℝ} (hx : x ≤ r) : θ*x ≤ 1 := by
    have h := (le_div_iff₀ hθ).mp hx
    simpa only [mul_comm] using h
  have hleft :
      (∫ x in (0 : ℝ)..b, lownerLambdaBC0Density θ x) = -2*b := by
    have he : (∫ x in (0 : ℝ)..b, lownerLambdaBC0Density θ x) =
        ∫ x in (0 : ℝ)..b, (-2 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hb
      intro x hx
      have hxb := hx.2.le
      have hx₁ := hxb.trans hb₁
      have hz := (le_div_iff₀ hsum).mp hxb
      have hb₀ : 0 ≤ 1-x := sub_nonneg.mpr hx₁
      have hcut : θ*x-(1-x) ≤ 0 := by nlinarith only [hz]
      unfold lownerLambdaBC0Density
      rw [min_eq_left (hm (hx₁.trans hr)),max_eq_right hb₀,max_eq_left hcut]
      norm_num
    rw [he,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  have hmid :
      (∫ x in b..1, lownerLambdaBC0Density θ x) = (1-b)*((2*(1+θ)*b-4)+(2*(1+θ)-4))/2 := by
    have he : (∫ x in b..1, lownerLambdaBC0Density θ x) =
        ∫ x in b..1, (2*(1+θ))*x+(-4) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hb₁
      intro x hx
      have hx₁ := hx.2.le
      have hz := (div_le_iff₀ hsum).mp hx.1.le
      have hb₀ : 0 ≤ 1-x := sub_nonneg.mpr hx₁
      have hcut : 0 ≤ θ*x-(1-x) := by nlinarith only [hz]
      unfold lownerLambdaBC0Density
      rw [min_eq_left (hm (hx₁.trans hr)),max_eq_right hb₀,max_eq_right hcut]
      ring
    rw [he,rowW_integral_affine_real _ _ _ _ hb₁]
    ring
  have hright :
      (∫ x in 1..r, lownerLambdaBC0Density θ x) = (r-1)*((2*θ-2)+(2*θ*r-2))/2 := by
    have he : (∫ x in 1..r, lownerLambdaBC0Density θ x) =
        ∫ x in 1..r, (2*θ)*x+(-2) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hr
      intro x hx
      have hx₁ := hx.1.le
      have hb₀ : 1-x ≤ 0 := sub_nonpos.mpr hx₁
      have hcut := mul_nonneg hθ.le (zero_le_one.trans hx₁)
      unfold lownerLambdaBC0Density
      rw [min_eq_left (hm hx.2.le),max_eq_left hb₀,sub_zero,max_eq_right hcut]
      ring
    rw [he,rowW_integral_affine_real _ _ _ _ hr]
    ring
  let hc := lownerLambdaBC0Density_continuous θ
  change (∫ x in 0..r, lownerLambdaBC0Density θ x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b r),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable b 1) (hc.intervalIntegrable 1 r),
    hleft,hmid,hright]
  dsimp only [b,r]
  field_simp [hθ.ne',hsum.ne']
  ring

/-- Exact first-pole integral with the depth-d normalization ladder. -/
theorem lownerLambda_BC0_depth_integral (d : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    (∫ x in (0 : ℝ)..(1/θ), lownerLambdaBC0Density θ x - ((d : ℝ) - 1)) =
      -((d : ℝ)/θ+θ/(1+θ)) := by
  rw [intervalIntegral.integral_sub
    ((lownerLambdaBC0Density_continuous θ).intervalIntegrable _ _) intervalIntegrable_const,
    lownerLambda_BC0_integral hθ hθ₁, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

end

end CatalanCore.Uniform.Content.Generic.UR
