module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set
attribute [local instance] Classical.propDecidable

theorem norm_signedOpening_le (U : Set ℂ) (a z : ℂ) :
    ‖signedOpening U a z‖ ≤ ‖a‖⁻¹ := by
  unfold signedOpening
  split_ifs <;> simp [norm_inv]

theorem signedOpening_eq_upper {U : Set ℂ} (hU : U ⊆ {z : ℂ | 0 < z.im})
    {z : ℂ} (hz : 0 < z.im) (a : ℂ) :
    signedOpening U a z = if z ∈ U then -a⁻¹ else 0 := by
  have hs : (starRingEnd ℂ) z ∉ U := by
    intro hh
    have hi := hU hh
    simp only [Set.mem_setOf_eq, Complex.star_def, Complex.conj_im] at hi
    linarith
  simp [signedOpening, hs]

/-- Disjoint upper openings and their reflected openings have disjoint coefficients. -/
theorem signedOpening_mul_eq_zero {U V : Set ℂ}
    (hU : U ⊆ {z : ℂ | 0 < z.im}) (hV : V ⊆ {z : ℂ | 0 < z.im})
    (hd : Disjoint U V) (a b z : ℂ) :
    signedOpening U a z * signedOpening V b z = 0 := by
  by_cases hzU : z ∈ U
  · have hzV : z ∉ V := fun hz => Set.disjoint_left.mp hd hzU hz
    have hsV : (starRingEnd ℂ) z ∉ V := by
      intro hh
      have hi := hV hh
      have hj := hU hzU
      simp only [Set.mem_setOf_eq, Complex.star_def, Complex.conj_im] at hi hj
      linarith
    simp [signedOpening, hzU, hzV, hsV]
  by_cases hsU : (starRingEnd ℂ) z ∈ U
  · have hsV : (starRingEnd ℂ) z ∉ V := fun hz => Set.disjoint_left.mp hd hsU hz
    have hzV : z ∉ V := by
      intro hh
      have hi := hU hsU
      have hj := hV hh
      simp only [Set.mem_setOf_eq, Complex.star_def, Complex.conj_im] at hi hj
      linarith
    simp [signedOpening, hzU, hsU, hzV, hsV]
  · simp [signedOpening, hzU, hsU]

/-- The column opening never produces a fourth displacement component. -/
theorem column_times_rowOpening_eq_zero {P : CatalanMeasure.Parametric.Parameters} {C : Curve P}
    {D : Lenses} {δ : ℝ} (hD : D.Adapted C δ) (a b c z : ℂ) :
    signedOpening D.column a z * (signedOpening D.rowLeft b z + signedOpening D.rowRight c z) = 0 := by
  have hdleft : Disjoint D.column D.rowLeft := by
    apply Set.disjoint_left.mpr
    intro w hwc hwr
    exact Set.disjoint_left.mp hD.column_outside_first (subset_closure hwc)
      (Or.inl (subset_closure (hD.rowLeft_in_first (subset_closure hwr))))
  have hdright : Disjoint D.column D.rowRight := by
    apply Set.disjoint_left.mpr
    intro w hwc hwr
    exact Set.disjoint_left.mp hD.column_outside_first (subset_closure hwc)
      (Or.inr (subset_closure (hD.rowRight_in_first (subset_closure hwr))))
  rw [mul_add, signedOpening_mul_eq_zero hD.column_upper hD.rowLeft_upper hdleft,
    signedOpening_mul_eq_zero hD.column_upper hD.rowRight_upper hdright, add_zero]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

