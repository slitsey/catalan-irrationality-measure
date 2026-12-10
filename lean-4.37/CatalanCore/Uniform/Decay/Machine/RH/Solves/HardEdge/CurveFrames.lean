module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CurveData
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PhysicalModule

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

noncomputable def phaseGauge (m a b c : ℂ) : Mat :=
  Matrix.diagonal (![Complex.exp (m * a), Complex.exp (m * b), Complex.exp (m * a), Complex.exp (m * c)] : Fin 4 → ℂ)

theorem phaseGauge_unit (m a b c : ℂ) : IsUnit (phaseGauge m a b c) := by
  rw [phaseGauge, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  fin_cases i <;> simp [isUnit_iff_ne_zero, Complex.exp_ne_zero]

theorem phaseGauge_analyticAt (m : ℂ) {a b c : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) (hc : AnalyticAt ℂ c z) :
    AnalyticAt ℂ (fun w => phaseGauge m (a w) (b w) (c w)) z := by
  apply analyticAt_matrix_of_entries
  intro r i
  fin_cases r <;> fin_cases i <;> dsimp [phaseGauge, Matrix.diagonal]
  all_goals norm_num
  all_goals fun_prop

noncomputable def CurveData.gauge {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (m : ℂ) (L : Mat) (z : ℂ) : Mat :=
  L * phaseGauge m ((X.S₀ z + X.A z) / 2) (X.S₁ z) (X.S₃ z)

noncomputable def CurveData.frame {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (p : Beta.Tuple) (m : ℂ) (L : Mat) (z : ℂ) : Mat :=
  physicalFrame p m X.H (X.gauge m L) z

theorem CurveData.gauge_unit {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (m : ℂ) {L : Mat} (hL : IsUnit L) (z : ℂ) : IsUnit (X.gauge m L z) :=
  hL.mul (phaseGauge_unit _ _ _ _)

theorem CurveData.gauge_analytic {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (m : ℂ) (L : Mat) : AnalyticOnNhd ℂ (X.gauge m L) X.U := by
  intro z hz
  obtain ⟨hA, hH, hf, hS0, hS1, hS3⟩ := X.analytic z hz
  exact analyticAt_const.fun_mul (phaseGauge_analyticAt m ((hS0.fun_add hA).div_const) hS1 hS3)

/-- The curve's analytic gauges preserve the physical frame's exactness on the punctured chart. -/
theorem CurveData.frame_exact {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (p : Beta.Tuple) (t k : ℂ) {m : ℂ} (hm : m ≠ 0)
    {L : Mat} (hL : IsUnit L) :
    SimpleEnd.ExactFrame (X.U \ {(-1 : ℂ)}) p t k (X.frame p m L) := by
  exact physicalFrame_exact p t k hm X.open_set X.negative_re
    (fun z hz => (X.analytic z hz).2.1) X.coefficient_ne
    (X.gauge_analytic m L) (fun z _ => X.gauge_unit m hL z)

/-- Every analytic multiplier and quotient is valid across the hard edge for the curve frame. -/
theorem CurveData.frame_module {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (p : Beta.Tuple) (t k : ℂ) {m : ℂ} (hm : m ≠ 0)
    {L : Mat} (hL : IsUnit L) :
    ∀ V : Set ℂ, IsOpen V → V ⊆ X.U →
      (∀ v : ℂ → Fin 4 → ℂ, RowOn V p t k v →
        ∃ h : ℂ → Fin 4 → ℂ, DifferentiableOn ℂ h V ∧
          ∀ z ∈ V, z.im ≠ 0 → h z = v z ᵥ* (X.frame p m L z)⁻¹) ∧
      (∀ h : ℂ → Fin 4 → ℂ, DifferentiableOn ℂ h V →
        RowOn V p t k (fun z => h z ᵥ* X.frame p m L z)) := by
  exact physicalFrame_module p t k hm X.open_set X.center X.negative_re
    (fun z hz => (X.analytic z hz).2.1) X.coefficient_ne
    (X.gauge_analytic m L) (fun z _ => X.gauge_unit m hL z)

#print axioms CurveData.frame_module

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

