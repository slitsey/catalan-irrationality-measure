module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.VerticalEnd
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.RealSigns
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Maximum

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex Bornology InnerProductSpace
open CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- On an exterior interval the negative lens phase has nonnegative inward derivative. -/
theorem imag_row_sheet_difference_nonneg {J : Fin 9} {x : ℝ}
    (hx : x ∈ C.interval J) (hx0 : x ≠ 0)
    (hJ : J = 0 ∨ J = 1 ∨ J = 6 ∨ J = 7 ∨ J = 8) :
    0 ≤ (C.y 1 x - C.y 0 x).im := by
  have h₀ := congrArg Complex.im (C.y_real J x hx hx0 0).2
  have h₁ := congrArg Complex.im (C.y_real J x hx hx0 1).2
  rcases hJ with rfl | rfl | rfl | rfl | rfl
  · simp [Ends.sheet, Equiv.swap_apply_def] at h₀ h₁
    simp only [Complex.sub_im]
    linarith
  · have hb := C.row_band x (Or.inl hx)
    simp [Ends.sheet, Equiv.swap_apply_def] at h₀ h₁
    simp only [Complex.sub_im]
    linarith
  · simp [Ends.sheet, Equiv.swap_apply_def] at h₀ h₁
    simp only [Complex.sub_im]
    linarith
  · have hb := C.row_band x (Or.inr hx)
    simp [Ends.sheet, Equiv.swap_apply_def] at h₀ h₁
    simp only [Complex.sub_im]
    linarith
  · simp [Ends.sheet, Equiv.swap_apply_def] at h₀ h₁
    simp only [Complex.sub_im]
    linarith

/-- The finite row ends are included in the inward derivative inequality. -/
theorem exists_nonneg_vertical_derivative_exterior {x : ℝ} (hx : x < -1 ∨ 1 < x) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivWithinAt
      (fun t : ℝ => -C.lensPhase ((x : ℂ) + (t : ℂ) * I)) d (Ici 0) 0 := by
  by_cases hL : x = C.uL
  · subst x
    refine ⟨0, le_rfl, ?_⟩
    convert C.hasDerivWithinAt_vertical_lensPhase_uL.neg using 1 <;> simp [Pi.neg_apply]
  by_cases hM₁ : x = C.m₁
  · subst x
    refine ⟨0, le_rfl, ?_⟩
    convert C.hasDerivWithinAt_vertical_lensPhase_m₁.neg using 1 <;> simp [Pi.neg_apply]
  by_cases hM₂ : x = C.m₂
  · subst x
    refine ⟨0, le_rfl, ?_⟩
    convert C.hasDerivWithinAt_vertical_lensPhase_m₂.neg using 1 <;> simp [Pi.neg_apply]
  have hx0 := (ordinary_of_exterior hx).2.1
  have hcalc {J : Fin 9} (hI : x ∈ C.interval J)
      (hJ : J = 0 ∨ J = 1 ∨ J = 6 ∨ J = 7 ∨ J = 8) :
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivWithinAt
        (fun t : ℝ => -C.lensPhase ((x : ℂ) + (t : ℂ) * I)) d (Ici 0) 0 := by
    refine ⟨(C.y 1 x - C.y 0 x).im, C.imag_row_sheet_difference_nonneg hI hx0 hJ, ?_⟩
    convert (C.hasDerivWithinAt_vertical_lensPhase hI hx0).neg using 1 <;> simp [Pi.neg_apply]
  rcases hx with hx | hx
  · by_cases hxL : x < C.uL
    · exact hcalc (by simpa [Ends.interval] using hxL : x ∈ C.interval 0) (Or.inl rfl)
    · have hxL' : C.uL < x := lt_of_le_of_ne (le_of_not_gt hxL) (Ne.symm hL)
      exact hcalc (by simpa [Ends.interval] using And.intro hxL' hx : x ∈ C.interval 1) (Or.inr (Or.inl rfl))
  · by_cases hxM₁ : x < C.m₁
    · exact hcalc (by simpa [Ends.interval] using And.intro hx hxM₁ : x ∈ C.interval 6) (Or.inr (Or.inr (Or.inl rfl)))
    · have hxM₁' : C.m₁ < x := lt_of_le_of_ne (le_of_not_gt hxM₁) (Ne.symm hM₁)
      by_cases hxM₂ : x < C.m₂
      · exact hcalc (by simpa [Ends.interval] using And.intro hxM₁' hxM₂ : x ∈ C.interval 7)
          (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have hxM₂' : C.m₂ < x := lt_of_le_of_ne (le_of_not_gt hxM₂) (Ne.symm hM₂)
        exact hcalc (by simpa [Ends.interval] using hxM₂' : x ∈ C.interval 8)
          (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- A negative real trace has nonnegative inward derivative after negating the phase. -/
theorem exists_nonneg_vertical_derivative_of_negative {x : ℝ} (hx : C.lensPhase x < 0) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivWithinAt
      (fun t : ℝ => -C.lensPhase ((x : ℂ) + (t : ℂ) * I)) d (Ici 0) 0 := by
  apply C.exists_nonneg_vertical_derivative_exterior
  by_contra h
  push_neg at h
  by_cases hcb : x < C.cb
  · have hp := C.lensPhase_pos_on_saturated x ⟨h.1, hcb⟩
    linarith
  · have hz := C.lensPhase_eq_zero_on_free x ⟨le_of_not_gt hcb, h.2⟩
    linarith

/-- Every negative reachable region escapes to infinity, including possible real contacts. -/
theorem negative_reachable_unbounded {p : ℂ} (hp : 0 ≤ p.im ∧ C.lensPhase p < 0) :
    ¬ IsBounded {z | LipJoined (positiveClosedUpper (fun w => -C.lensPhase w)) p z} := by
  apply reachable_closedUpper_unbounded C.continuousOn_lensPhase.neg C.harmonicOnNhd_lensPhase.neg
  · intro x hx
    exact C.exists_nonneg_vertical_derivative_of_negative (neg_pos.mp hx)
  · exact ⟨hp.1, neg_pos.mpr hp.2⟩

end Curve
end CatalanCore.Uniform.Decay.Machine.RH

