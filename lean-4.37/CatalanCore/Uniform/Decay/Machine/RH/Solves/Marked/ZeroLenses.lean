module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Lenses

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set CatalanMeasure.Parametric

/-- The closed trace exclusions remove every lens factor on one fixed zero neighbourhood. -/
theorem lensMatrix_one_near_zero {P : Parameters} (C : Curve P) {δ : ℝ} (D : Lenses)
    (hD : D.Adapted C δ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j : ℕ, ∀ t k : ℂ, ∀ o : Offset P, lensMatrix P D j t k o z = 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := C.order
  have hleft : (0 : ℂ) ∉ closure D.left := by
    intro hz
    apply Set.disjoint_left.mp hD.left_free hz
    exact ⟨(0 : ℝ), ⟨h2, by norm_num⟩, by simp⟩
  have hright : (0 : ℂ) ∉ closure D.right := by
    intro hz
    apply Set.disjoint_left.mp hD.right_free hz
    exact ⟨(0 : ℝ), ⟨h2.le, by norm_num⟩, by simp⟩
  have hrowL : (0 : ℂ) ∉ closure D.rowLeft := by
    intro hz
    have hx := (hD.rowLeft_trace (0 : ℝ)).mp hz
    linarith [hx.2]
  have hrowR : (0 : ℂ) ∉ closure D.rowRight := by
    intro hz
    have hx := (hD.rowRight_trace (0 : ℝ)).mp hz
    linarith [hx.1]
  have hcol : (0 : ℂ) ∉ closure D.column := by
    intro hz
    have hx := (hD.column_trace (0 : ℝ)).mp hz
    linarith [hx.1]
  simpa using lensMatrix_one_near_real P D 0 hleft hright hrowL hrowR hcol

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
