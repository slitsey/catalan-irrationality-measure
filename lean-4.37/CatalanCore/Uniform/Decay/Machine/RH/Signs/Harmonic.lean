module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Joukowski
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex InnerProductSpace
open CatalanMeasure.Parametric

theorem continuousAt_upperCpow_half {z : ℂ} (hz : 0 ≤ z.im) :
    ContinuousAt (upperCpow (1 / 2)) z := by
  have hc : ContinuousAt (fun w : ℂ => w ^ (1 / 2 : ℂ)) (-I * z) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using hz)) (by norm_num)
  exact continuousAt_const.mul (hc.comp (continuousAt_const.mul continuousAt_id))

namespace Beta

theorem continuousAt_sqUpper {z : ℂ} (hz : 0 ≤ z.im) : ContinuousAt sqUpper z := by
  have hm : ContinuousAt (fun w : ℂ => w - 1) z := continuousAt_id.sub continuousAt_const
  have hp : ContinuousAt (fun w : ℂ => w + 1) z := continuousAt_id.add continuousAt_const
  have hcm := (continuousAt_upperCpow_half (z := z - 1) (by simpa using hz)).comp (f := fun w : ℂ => w - 1) hm
  have hcp := (continuousAt_upperCpow_half (z := z + 1) (by simpa using hz)).comp (f := fun w : ℂ => w + 1) hp
  convert hcm.mul hcp using 1
  ext w
  rfl
theorem analyticAt_sqUpper_upper {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ sqUpper z := by
  apply analyticAt_sqUpper <;> apply Complex.mem_slitPlane_iff.mpr <;> left <;> simpa using hz

end Beta

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- The lens phase is continuous on the closed upper half plane. -/
theorem continuousOn_lensPhase : ContinuousOn C.lensPhase {z | 0 ≤ z.im} := by
  have hzlog : ContinuousOn (fun z : ℂ => Real.log ‖z + Beta.sqUpper z‖) {z | 0 ≤ z.im} := by
    intro z hz
    exact (((continuousAt_id.add (Beta.continuousAt_sqUpper hz)).norm).log
      (norm_ne_zero_iff.mpr (Beta.add_sqUpper_ne_zero z))).continuousWithinAt
  have hc := (Complex.continuous_re.comp_continuousOn ((C.g_cont 1).sub (C.g_cont 0))).add
    (hzlog.const_mul (2 * (P.g0 / P.n0 : ℝ)))
  apply hc.congr
  intro z hz
  simp only [lensPhase, Pi.add_apply, Pi.sub_apply, Function.comp_apply, Beta.z₂, Beta.sqUpper_eq_sq hz]

/-- The lens phase is harmonic in the open upper half plane. -/
theorem harmonicOnNhd_lensPhase : HarmonicOnNhd C.lensPhase {z | 0 < z.im} := by
  intro z hz
  have ho : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hg (k : Fin 4) : AnalyticAt ℂ (C.g k) z := by
    apply DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.im}) _ (ho.mem_nhds hz)
    intro w hw
    exact (C.g_deriv k w hw).differentiableAt.differentiableWithinAt
  have hlog := (analyticAt_id.add (Beta.analyticAt_sqUpper_upper hz)).harmonicAt_log_norm
    (Beta.add_sqUpper_ne_zero z)
  have hh := ((hg 1).sub (hg 0)).harmonicAt_re.add
    (hlog.const_smul (c := 2 * (P.g0 / P.n0 : ℝ)))
  apply (harmonicAt_congr_nhds (f₁ := C.lensPhase) ?_).mpr hh
  filter_upwards [ho.mem_nhds hz] with w hw
  simp only [lensPhase, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, id_eq,
    Beta.sqUpper_eq_sq (le_of_lt hw), Beta.z₂]

end Curve
end CatalanCore.Uniform.Decay.Machine.RH



