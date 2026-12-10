module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.RowPotential

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity
open Complex Filter Topology Set MeasureTheory CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem row_band_regular {P : Parameters} (S : PreparedCurve P) {I : Fin 9} {x : ℝ}
    (hI : I = 1 ∨ I = 7) (hx : x ∈ S.ends.interval I) : x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1 := by
  obtain ⟨hu,hc,hc0,hs,hs12,hs21,hm,hm12⟩ := S.ends.order
  rcases hI with rfl | rfl <;> simp [Ends.interval] at hx
  all_goals constructor; linarith
  all_goals constructor <;> linarith

theorem row_band_potential_derivative {P : Parameters} (S : PreparedCurve P) {I : Fin 9} {x : ℝ}
    (hI : I = 1 ∨ I = 7) (hx : x ∈ S.ends.interval I) : HasDerivAt (rowPotential S) 0 x := by
  obtain ⟨hm,h0,h1⟩ := row_band_regular S hI hx
  have hy := (S.sheets.y_real I x hx h0 0).2
  have hre : (S.y 0 x).re = (S.y 2 x).re := by
    rcases hI with rfl | rfl <;> simpa [Ends.sheet] using congrArg Complex.re hy
  simpa only [hre, sub_self] using row_potential_derivative S S.regular.admissible hx hm h0 h1

/-- The left normalization holds throughout its row band. -/
theorem left_row_potential_zero {P : Parameters} (S : PreparedCurve P) {x : ℝ}
    (hx : x ∈ S.ends.interval 1) : rowPotential S x = 0 := by
  have hxi : S.ends.uL < x ∧ x < -1 := hx
  have hc : ContinuousOn (rowPotential S) (Icc S.ends.uL x) := by
    intro z hz
    have hz1 : z < -1 := lt_of_le_of_lt hz.2 hxi.2
    exact (row_potential_continuousAt S (by linarith) (by linarith) (by linarith)).continuousWithinAt
  have hd : ∀ z ∈ Ioo S.ends.uL x, HasDerivAt (rowPotential S) 0 z := by
    intro z hz
    exact row_band_potential_derivative S (Or.inl rfl) ⟨hz.1, lt_trans hz.2 hxi.2⟩
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxi.1.le hc hd
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume S.ends.uL x)
  simp only [intervalIntegral.integral_zero] at hh
  have he : rowPotential S x = rowPotential S S.ends.uL := sub_eq_zero.mp hh.symm
  rw [he]
  exact S.integrals.g_row_left

/-- The right row-band potential is the negative period. -/
theorem period_eq_neg_right_potential {P : Parameters} (S : PreparedCurve P) {x : ℝ}
    (hx : x ∈ S.ends.interval 7) : S.period = -rowPotential S x := by
  have hxi : S.ends.m₁ < x ∧ x < S.ends.m₂ := hx
  have hm : 1 < S.ends.m₁ := S.ends.order.2.2.2.2.2.2.1
  have hc : ContinuousOn (rowPotential S) (Icc x S.ends.m₂) := by
    intro z hz
    have hz1 : 1 < z := lt_of_lt_of_le (lt_trans hm hxi.1) hz.1
    exact (row_potential_continuousAt S (by linarith) (by linarith) (by linarith)).continuousWithinAt
  have hd : ∀ z ∈ Ioo x S.ends.m₂, HasDerivAt (rowPotential S) 0 z := by
    intro z hz
    exact row_band_potential_derivative S (Or.inr rfl) ⟨lt_trans hxi.1 hz.1,hz.2⟩
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxi.2.le hc hd
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume x S.ends.m₂)
  simp only [intervalIntegral.integral_zero] at hh
  have he : rowPotential S S.ends.m₂ = rowPotential S x := sub_eq_zero.mp hh.symm
  change -rowPotential S S.ends.m₂ = -rowPotential S x
  rw [he]

end CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity

