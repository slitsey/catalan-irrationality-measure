module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Lift
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Tail
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Harmonic

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Topology
open CatalanMeasure.Parametric

theorem upperFold_star (z : ℂ) : upperFold (star z) = upperFold z := by
  simp [upperFold]

theorem norm_upperFold (z : ℂ) : ‖upperFold z‖ = ‖z‖ := by
  have hs : ‖upperFold z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [upperFold, Complex.normSq_apply, sq_abs, pow_two]
  nlinarith [norm_nonneg (upperFold z), norm_nonneg z]

namespace Curve
variable {P : Parameters} (C : Curve P)
noncomputable def reflectedLensPhase (z : ℂ) : ℝ := C.lensPhase (upperFold z)

theorem continuous_reflectedLensPhase : Continuous C.reflectedLensPhase :=
  C.continuousOn_lensPhase.comp_continuous continuous_upperFold
    (fun z => by simpa [upperFold] using abs_nonneg z.im)

theorem reflectedLensPhase_star (z : ℂ) : C.reflectedLensPhase (star z) = C.reflectedLensPhase z := by
  simp only [reflectedLensPhase, upperFold_star]

theorem reflectedLensPhase_eq {z : ℂ} (hz : 0 ≤ z.im) : C.reflectedLensPhase z = C.lensPhase z := by
  rw [reflectedLensPhase, upperFold_eq hz]

theorem reflectedLensPhase_lt_outside (hP : Admissible P) (c : ℝ) :
    ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → C.reflectedLensPhase z < c := by
  obtain ⟨R, hR⟩ := C.lensPhase_lt_outside hP c
  refine ⟨R, fun z hz => hR (upperFold z) ?_ ?_⟩
  · simpa [upperFold] using abs_nonneg z.im
  · simpa only [norm_upperFold] using hz
end Curve
end CatalanCore.Uniform.Decay.Machine.RH

