module
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Fields
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Roots
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Geometry
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

/-- The upper preimage remains in the closed upper half plane on the real axis. -/
theorem z₂_im_nonneg (x : ℝ) : 0 ≤ (Beta.z₂ x).im := by
  rw [Beta.z₂, Complex.add_im, Complex.ofReal_im, zero_add, Weights.sq_eq_upperSq]
  simp only [Complex.ofReal_im, le_refl, if_true]
  simp only [Weights.upperSq, Weights.upperSqrt, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
  positivity

/-- Rotation moves the entire real preimage path away from the logarithmic cut. -/
theorem rotated_z₂_slit (x : ℝ) : -Complex.I * Beta.z₂ x ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  have hn := z₂_im_nonneg x
  by_cases hz : (Beta.z₂ x).im = 0
  · right
    have hr : (Beta.z₂ x).re ≠ 0 := by
      intro h
      exact Beta.z₂_ne_zero (x : ℂ) (Complex.ext h hz)
    simpa using hr
  · left
    simpa using lt_of_le_of_ne hn (Ne.symm hz)

/-- A continuous argument of the real upper preimage, equal to pi on the negative ray
and zero on the positive ray. The rotated logarithm avoids an artificial cut. -/
noncomputable def angle (x : ℝ) : ℝ := (Complex.log (-Complex.I * Beta.z₂ x)).im + Real.pi / 2

theorem continuous_angle : Continuous angle := by
  apply Continuous.add _ continuous_const
  apply Complex.continuous_im.comp
  apply continuous_iff_continuousAt.mpr
  intro x
  have hq : Continuous (fun t : ℝ => Beta.z₂ t) :=
    Solves.continuousOn_z₂_upper.comp_continuous Complex.continuous_ofReal (fun _ => by simp)
  have hm : ContinuousAt (fun t : ℝ => -Complex.I * Beta.z₂ t) x := continuousAt_const.mul hq.continuousAt
  exact (continuousAt_clog (rotated_z₂_slit x)).comp (f := fun t : ℝ => -Complex.I * Beta.z₂ t) hm

theorem hasDerivAt_angle {x : ℝ} (hm : x ≠ -1) (hp : x ≠ 1) :
    HasDerivAt angle (1 / Beta.sq (x : ℂ)).im x := by
  have hs := Beta.hasDerivAt_sqUpper_real hm hp
  have hq := (hasDerivAt_id (x : ℂ)).add hs
  have hmatch : (x : ℂ) + Beta.sqUpper x = Beta.z₂ x := by
    rw [Beta.sqUpper_eq_sq (show 0 ≤ (x : ℂ).im by simp)]; rfl
  have hd := (hq.const_mul (-Complex.I)).clog (by simpa [hmatch] using rotated_z₂_slit x)
  have hdv : (-Complex.I * (1 + (x : ℂ) / Beta.sqUpper x)) /
      (-Complex.I * ((x : ℂ) + Beta.sqUpper x)) = 1 / Beta.sqUpper x := by
    have hs0 : Beta.sqUpper (x : ℂ) ≠ 0 := Beta.sqUpper_ne_zero (by exact_mod_cast hm) (by exact_mod_cast hp)
    field_simp [hs0, Beta.add_sqUpper_ne_zero (x : ℂ)]
    ring
  simp only [Pi.add_apply, id_eq] at hd
  rw [hdv] at hd
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal
  have he : (fun t : ℝ => (Complex.log (-Complex.I * ((t : ℂ) + Beta.sqUpper t))).im) =
      fun t : ℝ => (Complex.log (-Complex.I * Beta.z₂ t)).im := by
    funext t; rw [Beta.sqUpper_eq_sq (show 0 ≤ (t : ℂ).im by simp)]; rfl
  change HasDerivAt (fun t : ℝ => (Complex.log (-Complex.I * ((t : ℂ) + Beta.sqUpper t))).im) (1 / Beta.sqUpper (x : ℂ)).im x at hi
  rw [he] at hi
  rw [Beta.sqUpper_eq_sq (show 0 ≤ (x : ℂ).im by simp)] at hi
  convert! hi.add_const (Real.pi / 2) using 1

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
