module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.RowSigns
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.ColumnSigns
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LensReal

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set CatalanMeasure.Parametric

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- All six real-axis phase inequalities follow from the curve fields. -/
theorem real_signs (hP : Admissible P) :
    (∀ x ∈ C.interval 1 ∪ C.interval 7, C.rowPhase x = 0) ∧ (∀ x ∈ C.interval 0 ∪ C.interval 6 ∪ C.interval 8, C.rowPhase x < 0) ∧
    (∀ x ∈ C.interval 4, C.colPhase x = 0) ∧ (∀ x ∈ Ioo 0 C.s₁ ∪ C.interval 5, C.colPhase x < 0) ∧
    (∀ x ∈ Icc C.cb 1, C.lensPhase x = 0) ∧ (∀ x ∈ Ico (-1) C.cb, 0 < C.lensPhase x) := by
  refine ⟨C.rowPhase_eq_zero_on_bands hP, C.rowPhase_neg_on_gaps hP, ?_,
    C.colPhase_neg_on_gaps, C.lensPhase_eq_zero_on_free, C.lensPhase_pos_on_saturated⟩
  intro x hx
  apply C.colPhase_eq_zero_on_band x
  have hxx : x ∈ Ioo C.s₁ C.s₂ := by simpa [Ends.interval] using hx
  exact ⟨le_of_lt hxx.1, le_of_lt hxx.2⟩

#print axioms real_signs

end Curve
end CatalanCore.Uniform.Decay.Machine.RH
