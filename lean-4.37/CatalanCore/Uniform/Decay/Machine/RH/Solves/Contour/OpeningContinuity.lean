module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OpeningFactors
@[expose] public section
set_option autoImplicit false
open Complex Set Filter Topology CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
open Seams

theorem rowLog_continuousAt (P : Parameters) {z : ℂ} (hz : z.im ≠ 0) : ContinuousAt (rowLog P) z := by
  have hz0 : z ≠ 0 := by intro hh; simp [hh] at hz
  have hz1 : z ≠ 1 := by intro hh; simp [hh] at hz
  have hq := (z₂_analyticAt_nonreal hz).continuousAt.norm.log (norm_ne_zero_iff.mpr (Beta.z₂_ne_zero z))
  have hA := ((continuousAt_const.sub (continuousAt_const.div continuousAt_id hz0)).norm).log
    (norm_ne_zero_iff.mpr (Weights.one_sub_inv_ne_zero hz0 hz1))
  have hZ := continuousAt_id.norm.log (norm_ne_zero_iff.mpr hz0)
  exact ((continuousAt_const.mul hq).add (continuousAt_const.mul hA)).sub (continuousAt_const.mul hZ)

theorem columnLog_continuousAt (P : Parameters) {z : ℂ} (hz : z.im ≠ 0) : ContinuousAt (columnLog P) z := by
  have hz0 : z ≠ 0 := by intro hh; simp [hh] at hz
  have hz1 : z ≠ 1 := by intro hh; simp [hh] at hz
  have hZ := continuousAt_id.norm.log (norm_ne_zero_iff.mpr hz0)
  have h1 := (continuousAt_const.sub continuousAt_id).norm.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz1.symm))
  exact (continuousAt_const.mul hZ).add (continuousAt_const.mul h1)

theorem row_band_phase_continuousAt {P : Parameters} (hP : Admissible P) (C : Curve P) (e : ℝ)
    (he0 : e ≠ 0) (he1 : e ≠ 1) (hmeet : MeetAt (1/2) e (C.y 0) (C.y 2))
    (hbase : C.rowPhase e = 0) {z : ℂ} (hz : 0 < z.im) : ContinuousAt (bandPhase C 0 2 e) z := by
  have hf : ContinuousAt (fun w => (C.g 0 w-C.g 2 w).re+rowLog P w/(P.n0 : ℝ)) z :=
    by simpa only [Function.comp_def,Pi.sub_def,Pi.add_def] using (Complex.continuous_re.continuousAt.comp ((C.g_deriv 0 z hz).continuousAt.sub (C.g_deriv 2 z hz).continuousAt)).add ((rowLog_continuousAt P (ne_of_gt hz)).div_const _)
  apply hf.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
  exact row_band_phase hP C e he0 he1 hmeet hbase hw

theorem column_band_phase_continuousAt {P : Parameters} (hP : Admissible P) (C : Curve P) (e : ℝ)
    (he : e ∈ Ioo (0 : ℝ) 1) (hmeet : MeetAt (1/2) e (C.y 2) (C.y 3))
    (hbase : C.colPhase e = 0) {z : ℂ} (hz : 0 < z.im) : ContinuousAt (bandPhase C 2 3 e) z := by
  have hf : ContinuousAt (fun w => (C.g 2 w-C.g 3 w).re+columnLog P w/(P.n0 : ℝ)) z :=
    by simpa only [Function.comp_def,Pi.sub_def,Pi.add_def] using (Complex.continuous_re.continuousAt.comp ((C.g_deriv 2 z hz).continuousAt.sub (C.g_deriv 3 z hz).continuousAt)).add ((columnLog_continuousAt P (ne_of_gt hz)).div_const _)
  apply hf.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
  exact column_band_phase hP C e he hmeet hbase hw

theorem inverse_rowPrefactor_continuousAt (P : Parameters) (o : Offset P) (right : Bool)
    {z : ℂ} (hz : z.im ≠ 0) : ContinuousAt (fun w => (rowPrefactor P o right 1 w)⁻¹) z := by
  have hz0 : z ≠ 0 := by intro hh; simp [hh] at hz
  have hz1 : z ≠ 1 := by intro hh; simp [hh] at hz
  have hzm : z ≠ -1 := by intro hh; simp [hh] at hz
  have hs := Weights.sq_ne_zero hz1 hzm
  have hc : -(Real.pi*Complex.I)*(if right then (1 : ℂ)/2 else 1) ≠ 0 := by
    cases right <;> simp [Real.pi_ne_zero,Complex.I_ne_zero]
  have ho := Weights.offsetRow_ne_zero P o 0 hz0 hz1
  have ha : AnalyticAt ℂ (rowPrefactor P o right 1) z :=
    (analyticAt_const.div (sq_analyticAt_nonreal hz) hs).mul (offsetRow_analyticAt_nonreal P o 0 hz)
  exact (ha.inv (mul_ne_zero (div_ne_zero hc hs) ho)).continuousAt

theorem inverse_offsetColumn_continuousAt (P : Parameters) (o : Offset P)
    {z : ℂ} (hz : z.im ≠ 0) : ContinuousAt (fun w => (offsetColumn P o w)⁻¹) z := by
  have hz0 : z ≠ 0 := by intro hh; simp [hh] at hz
  have hz1 : z ≠ 1 := by intro hh; simp [hh] at hz
  have ha : AnalyticAt ℂ (offsetColumn P o) z :=
    (analyticAt_id.zpow hz0).mul ((analyticAt_const.sub analyticAt_id).zpow (sub_ne_zero.mpr hz1.symm))
  exact (ha.inv (Weights.offsetColumn_ne_zero P o hz0 hz1)).continuousAt

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof


