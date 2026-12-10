module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Assembly
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.FrameLimit
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.NormalizedTail

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem infinity_local {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ : ℝ} (hδ : 0 < δ) (D : Lenses) (hD : D.Adapted C δ) :
    ∃ R : ℝ, 1 < R ∧ Nonempty (Local P C δ D (exterior R)) := by
  obtain ⟨A⟩ := densityData_exists hP C
  obtain ⟨R0, hR0, hL0, hM0, hLens0⟩ := exists_exterior_radius C D hD
  let R := max R0 (8 / A.S)
  have hRR0 : R0 ≤ R := le_max_left _ _
  have hRS : 8 / A.S ≤ R := le_max_right _ _
  have hR : 1 < R := hR0.trans_le hRR0
  have hRpos : 0 ≤ R := (zero_lt_one.trans hR).le
  have hL : -C.uL ≤ R := hL0.le.trans hRR0
  have hM : C.m₂ ≤ R := hM0.le.trans hRR0
  have hLens : ∀ z ∈ exterior R, ∀ j t k o, lensMatrix P D j t k o z = 1 := by
    intro z hz j t k o
    exact hLens0 z (show R0 < ‖z‖ from hRR0.trans_lt hz) j t k o
  refine ⟨R, hR, ?_⟩
  apply local_of_scalar C δ D hR hL hM (physicalFrame A)
    (fun j t k o z => normalizedTail A j t k o 0 z)
    (fun j t k o z => normalizedTail A j t k o 1 z) A.start
  · intro j hj t _ k _ o
    exact physicalFrame_exact A hR hL hM hRS hj t k o
  · intro j _ t _ k _ o z hz _
    rw [normalizedFrame, hLens z hz j t k o, Matrix.mul_one]
    rw [physicalFrame, physicalFrame_factor]
    exact Matrix.mul_nonsing_inv_cancel_right (outer C j z) _
      ((Matrix.isUnit_iff_isUnit_det _).mp (outer_unit C j z))
  · intro ε hε
    filter_upwards [normalizedTail_small hP A hδ hε] with j hj
    intro t ht k hk o z hz him
    exact hj t ht k hk o z (inverse_small_on_exterior A hRpos hRS hz) him
  · intro j hj t _ k _ o
    exact physicalFrame_limit A hj t k o

#print axioms infinity_local

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
