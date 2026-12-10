module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Infinity

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Bornology
open CatalanMeasure.Parametric

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- Every fixed sublevel contains the upper exterior of a sufficiently large disc. -/
theorem lensPhase_lt_outside (hP : Admissible P) (c : ℝ) :
    ∃ R : ℝ, ∀ z : ℂ, 0 ≤ z.im → R < ‖z‖ → C.lensPhase z < c := by
  have hev : ∀ᶠ z in cobounded ℂ, 0 ≤ z.im → C.lensPhase z < c :=
    Filter.eventually_inf_principal.mp (C.lensPhase_eventually_lt hP c)
  have hb : IsBounded {z : ℂ | ¬ (0 ≤ z.im → C.lensPhase z < c)} := by
    rw [isBounded_def]
    simpa only [Filter.Eventually, compl_setOf, not_not] using hev
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨R, ?_⟩
  intro z hz hnorm
  by_contra hbad
  have hm : z ∈ {z : ℂ | ¬ (0 ≤ z.im → C.lensPhase z < c)} :=
    fun h => hbad (h hz)
  exact (not_le_of_gt hnorm) (hR z hm)

/-- The negative real tail can be taken strictly to the left of the row band. -/
theorem exists_left_tail (hP : Admissible P) (c : ℝ) :
    ∃ xL : ℝ, xL < C.uL ∧ ∀ x ≤ xL, C.lensPhase x < c := by
  obtain ⟨R, hR⟩ := C.lensPhase_lt_outside hP c
  refine ⟨min (C.uL - 1) (-|R| - 1), ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · intro x hx
    have hmin := min_le_right (C.uL - 1) (-|R| - 1)
    have hxneg : x < 0 := by linarith [abs_nonneg R]
    apply hR (x : ℂ) (by simp)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hxneg]
    linarith [le_abs_self R]

end Curve
end CatalanCore.Uniform.Decay.Machine.RH

