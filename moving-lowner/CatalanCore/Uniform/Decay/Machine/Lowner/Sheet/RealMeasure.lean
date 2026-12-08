module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ClockMeasure
public import CatalanCore.Uniform.Decay.Class.ClassDCarrier

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes

noncomputable def affineLeg (a b : ℝ) (hab : a < b) : AnalyticLeg where
  γ := fun z => (a : ℂ) + ((b-a : ℝ) : ℂ)*z
  W := univ
  isOpen_W := isOpen_univ
  Icc_subset := by simp
  differentiableOn := ((differentiable_id.const_mul _).const_add _).differentiableOn
  deriv_ne_zero := by
    intro t ht
    have hd : HasDerivAt (fun z : ℂ => (a : ℂ) + ((b-a : ℝ) : ℂ)*z) ((b-a : ℝ) : ℂ) (t : ℂ) := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id (t : ℂ)).const_mul (((b-a : ℝ) : ℂ))).const_add (a : ℂ)
    rw [hd.deriv]
    simpa using (show ((b-a : ℝ) : ℂ) ≠ 0 by exact_mod_cast sub_ne_zero.mpr hab.ne')
  injOn := by
    intro s hs t ht he
    have hh := congrArg Complex.re he
    simp only [add_re, ofReal_re, mul_re, ofReal_im, mul_zero, sub_zero] at hh
    nlinarith

theorem affine_leg_transform (a b : ℝ) (hab : a < b) (d : ℝ) (z : ℂ) :
    legTransform (affineLeg a b hab) (fun _ => (((b-a)*d : ℝ) : ℂ)) z =
      d • (∫ x in a..b, (z - (x : ℂ))⁻¹) := by
  have hf : ContinuousOn (fun t : ℝ => a+(b-a)*t) (uIcc (0 : ℝ) 1) := by fun_prop
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => a+(b-a)*t) (b-a) t := by
    simpa using ((hasDerivAt_id t).const_mul (b-a)).const_add a
  have he := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := fun x : ℝ => (z - (x : ℂ))⁻¹) hf (fun t _ => hd t) (fun _ _ => sub_nonneg.mpr hab.le)
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at he
  rw [← he, ← intervalIntegral.integral_smul]
  unfold legTransform kern
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp [affineLeg]
  simp only [Complex.real_smul, ofReal_mul, ofReal_add, ofReal_sub, div_eq_mul_inv]
  ring

theorem intervalPiece_cauchy (p : Piece) (hw : 0 ≤ p.w) (hab : p.lo ≤ p.hi) (z : ℂ) :
    cauchyTransform (intervalPieceMeasure p) z =
      p.w • (∫ x in p.lo..p.hi, (z - (x : ℂ))⁻¹) := by
  unfold cauchyTransform intervalPieceMeasure
  have hk : Measurable (fun s : ℂ => (z-s)⁻¹) := (measurable_const.sub measurable_id).inv
  rw [integral_smul_measure, ENNReal.toReal_ofReal hw,
    integral_map Complex.continuous_ofReal.measurable.aemeasurable hk.aestronglyMeasurable,
    intervalIntegral.integral_of_le hab]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.affine_leg_transform
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.intervalPiece_cauchy
