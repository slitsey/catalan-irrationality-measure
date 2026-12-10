module

public import CatalanCore.Uniform.Decay.Machine.RH.Curve
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.RealSigns
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Lens

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # Piece 7: the inequalities of the curve -/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- **Piece 7a.** The inequalities on the real line. -/
theorem signs (hP : Admissible P) :
    (∀ x ∈ C.interval 1 ∪ C.interval 7, C.rowPhase x = 0) ∧ (∀ x ∈ C.interval 0 ∪ C.interval 6 ∪ C.interval 8, C.rowPhase x < 0) ∧
    (∀ x ∈ C.interval 4, C.colPhase x = 0) ∧ (∀ x ∈ Ioo 0 C.s₁ ∪ C.interval 5, C.colPhase x < 0) ∧
    (∀ x ∈ Icc C.cb 1, C.lensPhase x = 0) ∧ (∀ x ∈ Ico (-1) C.cb, 0 < C.lensPhase x) := by
  exact C.real_signs hP

#print axioms signs

/-- **Piece 7b.** The left lens: a path in the upper half plane from `cb` to the far left, along which the lens is small. -/
theorem lens (hP : Admissible P) : ∃ (xL : ℝ) (γ : ℝ → ℂ) (r : ℝ), xL < C.uL ∧ 0 < r ∧ (∀ x ≤ xL, C.lensPhase x < -1) ∧ Continuous γ ∧
    γ 1 = xL ∧ (∀ s ∈ Icc (0 : ℝ) r, γ s = C.cb + s * Complex.exp (Real.pi / 3 * Complex.I)) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).im) ∧
    ∀ s ∈ Ioc (0 : ℝ) 1, C.lensPhase (γ s) < 0 := by
  exact C.exists_lens_path hP

#print axioms lens

end Curve

end CatalanCore.Uniform.Decay.Machine.RH


