module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.BandIntegral
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.RowSigns

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex CatalanMeasure.Parametric

theorem upperRowPhase_real {P : Parameters} (C : Curve P) (x : ℝ) :
    upperRowPhase C x = C.rowPhase x := by
  have he : (1 : ℂ) - 1 / (x : ℂ) = ((1 - 1 / x : ℝ) : ℂ) := by push_cast; rfl
  simp only [upperRowPhase, Curve.rowPhase, he, Complex.norm_real, Real.norm_eq_abs]

theorem upperColumnPhase_real {P : Parameters} (C : Curve P) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    upperColumnPhase C x = C.colPhase x := by
  have he : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
  simp only [upperColumnPhase, Curve.colPhase, he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx.1, abs_of_pos (sub_pos.mpr hx.2)]

theorem row_bandPhase_eq {P : Parameters} (hP : Admissible P) (C : Curve P) {e : ℝ} {z : ℂ}
    (hz : 0 < z.im) (he0 : e ≠ 0) (he1 : e ≠ 1) (hem : e ≠ -1)
    (hmeet : MeetAt (1 / 2) e (C.y 0) (C.y 2)) (hnorm : C.rowPhase e = 0) :
    bandPhase C 0 2 e z = upperRowPhase C z := by
  rw [row_band_integral hP C hz he0 he1 hem hmeet, upperRowPhase_real, hnorm, sub_zero]

theorem column_bandPhase_eq {P : Parameters} (C : Curve P) {e : ℝ} {z : ℂ}
    (hz : 0 < z.im) (he : e ∈ Ioo (0 : ℝ) 1)
    (hmeet : MeetAt (1 / 2) e (C.y 2) (C.y 3)) (hnorm : C.colPhase e = 0) :
    bandPhase C 2 3 e z = upperColumnPhase C z := by
  rw [column_band_integral C hz (ne_of_gt he.1) (ne_of_lt he.2) (by linarith [he.1]) hmeet,
    upperColumnPhase_real C he, hnorm, sub_zero]

/-- Either row opening has nonnegative normalized row phase. -/
theorem row_opening_phase_nonneg {P : Parameters} (hP : Admissible P) (C : Curve P)
    {D : Lenses} {δ : ℝ} (hD : D.Adapted C δ) {z : ℂ}
    (hz : 0 < z.im) (hmem : z ∈ closure D.rowLeft ∪ closure D.rowRight) :
    0 ≤ upperRowPhase C z := by
  rcases C.order with ⟨hL, hcbL, hcb0, hs0, hss, hs1, hm1, hmm⟩
  rcases hmem with hl | hr
  · have hh := hD.rowLeft_positive z hl hz
    rw [row_bandPhase_eq hP C hz (by linarith) (by linarith) (ne_of_lt hL)
      C.end_uL.1 (C.g_row C.uL (Or.inl rfl))] at hh
    exact hh.le
  · have hnorm : C.rowPhase C.m₁ = 0 := C.rowPhase_eq_zero_right_closed hP C.m₁ ⟨le_rfl, hmm.le⟩
    have hh := hD.rowRight_positive z hr hz
    rw [row_bandPhase_eq hP C hz (by linarith) (ne_of_gt hm1) (by linarith) C.end_m₁.1 hnorm] at hh
    exact hh.le

theorem column_opening_phase_nonneg {P : Parameters} (C : Curve P)
    {D : Lenses} {δ : ℝ} (hD : D.Adapted C δ) {z : ℂ}
    (hz : 0 < z.im) (hmem : z ∈ closure D.column) : 0 ≤ upperColumnPhase C z := by
  rcases C.order with ⟨hL, hcbL, hcb0, hs0, hss, hs1, hm1, hmm⟩
  have hh := hD.column_positive z hmem hz
  rw [column_bandPhase_eq C hz ⟨hs0, by linarith⟩ C.end_s₁.1 C.g_col] at hh
  exact hh.le

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
