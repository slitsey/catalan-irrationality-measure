module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SegmentSeparation
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FactorNorms
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.BandPotential
@[expose] public section
set_option autoImplicit false
open Filter Topology Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
open Seams

theorem row_potential_eq {P : Parameters} (hP : Admissible P) (C : Curve P) {η : ℝ} (hη : 0 < η)
    {z : ℂ} (hz : 0 ≤ z.im) (hnorm : η ≤ ‖z‖) (hnorm1 : η ≤ ‖z-1‖) :
    C.rowBandPotential η z = (C.g 0 z-C.g 2 z).re+rowLog P z/(P.n0 : ℝ) := by
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hP.1
  have hz0 := norm_pos_iff.mp (hη.trans_le hnorm)
  have hz1 := norm_pos_iff.mp (hη.trans_le hnorm1)
  have hA : 1-1/z = (z-1)/z := by field_simp [hz0]
  have hlog : Real.log ‖1-1/z‖ = Real.log ‖z-1‖-Real.log ‖z‖ := by
    rw [hA,norm_div,Real.log_div (norm_ne_zero_iff.mpr hz1) (norm_ne_zero_iff.mpr hz0)]
  unfold Curve.rowBandPotential correctedPotential rowLog
  rw [upperFold_eq hz,regularizedLogNorm_eq hnorm1,regularizedLogNorm_eq hnorm,Beta.sqUpper_eq_sq hz,hlog]
  simp only [Beta.z₂]
  push_cast
  field_simp [hn]
  ring

theorem column_potential_eq {P : Parameters} (hP : Admissible P) (C : Curve P) {η : ℝ}
    {z : ℂ} (hz : 0 ≤ z.im) (hnorm : η ≤ ‖z‖) (hnorm1 : η ≤ ‖z-1‖) :
    C.columnBandPotential η z = (C.g 2 z-C.g 3 z).re+columnLog P z/(P.n0 : ℝ) := by
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hP.1
  unfold Curve.columnBandPotential correctedPotential columnLog
  rw [upperFold_eq hz,regularizedLogNorm_eq hnorm1,regularizedLogNorm_eq hnorm]
  simp only [zero_mul,add_zero,norm_sub_rev (1 : ℂ) z]
  push_cast
  field_simp [hn]
  ring

/-- The row opening phase agrees with the corrected primitive throughout the upper half plane. -/
theorem row_band_phase {P : Parameters} (hP : Admissible P) (C : Curve P) (e : ℝ)
    (he0 : e ≠ 0) (he1 : e ≠ 1) (hmeet : MeetAt (1/2) e (C.y 0) (C.y 2))
    (hbase : C.rowPhase e = 0) {z : ℂ} (hz : 0 < z.im) :
    bandPhase C 0 2 e z = (C.g 0 z-C.g 2 z).re+rowLog P z/(P.n0 : ℝ) := by
  obtain ⟨η,hη,hseg⟩ := segment_away_poles e he0 he1 z hz
  have he := hseg 0 ⟨le_rfl,by norm_num⟩
  have hzee := hseg 1 ⟨by norm_num,le_rfl⟩
  have heN : η ≤ ‖(e : ℂ)‖ := by simpa using he.1.le
  have heN1 : η ≤ ‖(e : ℂ)-1‖ := by simpa using he.2.le
  have hzN : η ≤ ‖z‖ := by simpa using hzee.1.le
  have hzN1 : η ≤ ‖z-1‖ := by simpa using hzee.2.le
  have hi := C.rowBandPotential_integral hη hmeet hz (fun t ht => hseg t ⟨ht.1.le,ht.2.le⟩)
  change bandPhase C 0 2 e z = C.rowBandPotential η z-C.rowBandPotential η e at hi
  rw [C.rowBandPotential_real he0 he1 heN heN1,hbase,sub_zero,row_potential_eq hP C hη hz.le hzN hzN1] at hi
  exact hi

/-- The column opening has the corresponding global upper-half-plane primitive. -/
theorem column_band_phase {P : Parameters} (hP : Admissible P) (C : Curve P) (e : ℝ)
    (he : e ∈ Ioo (0 : ℝ) 1) (hmeet : MeetAt (1/2) e (C.y 2) (C.y 3))
    (hbase : C.colPhase e = 0) {z : ℂ} (hz : 0 < z.im) :
    bandPhase C 2 3 e z = (C.g 2 z-C.g 3 z).re+columnLog P z/(P.n0 : ℝ) := by
  obtain ⟨η,hη,hseg⟩ := segment_away_poles e (ne_of_gt he.1) (ne_of_lt he.2) z hz
  have hee := hseg 0 ⟨le_rfl,by norm_num⟩
  have hzee := hseg 1 ⟨by norm_num,le_rfl⟩
  have heN : η ≤ ‖(e : ℂ)‖ := by simpa using hee.1.le
  have heN1 : η ≤ ‖(e : ℂ)-1‖ := by simpa using hee.2.le
  have hzN : η ≤ ‖z‖ := by simpa using hzee.1.le
  have hzN1 : η ≤ ‖z-1‖ := by simpa using hzee.2.le
  have hi := C.columnBandPotential_integral hη hmeet hz (fun t ht => hseg t ⟨ht.1.le,ht.2.le⟩)
  change bandPhase C 2 3 e z = C.columnBandPotential η z-C.columnBandPotential η e at hi
  rw [C.columnBandPotential_real he heN heN1,hbase,sub_zero,column_potential_eq hP C hz.le hzN hzN1] at hi
  exact hi

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof


