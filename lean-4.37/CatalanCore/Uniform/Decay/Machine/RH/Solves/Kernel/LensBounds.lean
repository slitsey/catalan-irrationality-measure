module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.ReflectedOpenings

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex CatalanMeasure.Parametric

theorem signed_row_opening_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) {t z : ℂ} (ht : ‖t‖ = 1) (h0 : z ≠ 0) (h1 : z ≠ 1)
    (U : Set ℂ) (hU : U ⊆ {w : ℂ | 0 < w.im}) (right : Bool)
    (hphase : ∀ w ∈ U, 0 ≤ upperRowPhase C w) :
    ‖signedOpening U (rawRowWeight (Beta.nominal P j) t right z) z‖ *
      Real.exp ((P.n0 * j : ℝ) * (C.g 2 (upperProjection z)).re) ≤
      (((if right then 2 else 1) / Real.pi) * ‖Beta.sq z‖) *
        Real.exp ((P.n0 * j : ℝ) * (C.g 0 (upperProjection z)).re) := by
  apply signedOpening_bound_of_active
  · cases right <;> positivity
  · intro hactive
    have hw := upperProjection_mem_of_opening hU hactive
    have hh := row_coefficient_weight_bound hP C j ht (reflected_ordinary h0 h1).1
      (reflected_ordinary h0 h1).2 right (hphase _ hw)
    rwa [inverse_rawRowWeight_reflection P j ht h0 h1, reflected_sq_norm] at hh

theorem signed_column_opening_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1)
    (U : Set ℂ) (hU : U ⊆ {w : ℂ | 0 < w.im})
    (hphase : ∀ w ∈ U, 0 ≤ upperColumnPhase C w) :
    let p := Beta.nominal P j
    ‖signedOpening U (z ^ p.b * (1 - z) ^ p.q) z‖ *
      Real.exp (-((P.n0 * j : ℝ) * (C.g 2 (upperProjection z)).re)) ≤
      Real.exp (-((P.n0 * j : ℝ) * (C.g 3 (upperProjection z)).re)) := by
  dsimp
  apply signedOpening_bound_of_active
  · positivity
  · intro hactive
    have hw := upperProjection_mem_of_opening hU hactive
    have hh := column_coefficient_weight_bound hP C j (reflected_ordinary h0 h1).1
      (reflected_ordinary h0 h1).2 (hphase _ hw)
    dsimp at hh
    rwa [inverse_columnWeight_reflection P j h0 h1] at hh

/-- The sum of the two physical row openings has one uniform prefactor. -/
theorem row_opening_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    {D : Lenses} {δ : ℝ} (hD : D.Adapted C δ) (j : ℕ) {t z : ℂ}
    (ht : ‖t‖ = 1) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ‖signedOpening D.rowLeft (rawRowWeight (Beta.nominal P j) t false z) z +
      signedOpening D.rowRight (rawRowWeight (Beta.nominal P j) t true z) z‖ *
      Real.exp ((P.n0 * j : ℝ) * (C.g 2 (upperProjection z)).re) ≤
      (3 / Real.pi * ‖Beta.sq z‖) * Real.exp ((P.n0 * j : ℝ) * (C.g 0 (upperProjection z)).re) := by
  have hl := signed_row_opening_bound hP C j ht h0 h1 D.rowLeft hD.rowLeft_upper false
    (fun w hw => row_opening_phase_nonneg hP C hD (hD.rowLeft_upper hw) (Or.inl (subset_closure hw)))
  have hr := signed_row_opening_bound hP C j ht h0 h1 D.rowRight hD.rowRight_upper true
    (fun w hw => row_opening_phase_nonneg hP C hD (hD.rowRight_upper hw) (Or.inr (subset_closure hw)))
  calc
    _ ≤ (‖signedOpening D.rowLeft (rawRowWeight (Beta.nominal P j) t false z) z‖ +
        ‖signedOpening D.rowRight (rawRowWeight (Beta.nominal P j) t true z) z‖) *
        Real.exp ((P.n0 * j : ℝ) * (C.g 2 (upperProjection z)).re) :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
    _ = _ := add_mul _ _ _
    _ ≤ _ := add_le_add hl hr
    _ = _ := by norm_num; ring

theorem column_opening_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    {D : Lenses} {δ : ℝ} (hD : D.Adapted C δ) (j : ℕ) {z : ℂ}
    (h0 : z ≠ 0) (h1 : z ≠ 1) :
    let p := Beta.nominal P j
    ‖signedOpening D.column (z ^ p.b * (1 - z) ^ p.q) z‖ *
      Real.exp (-((P.n0 * j : ℝ) * (C.g 2 (upperProjection z)).re)) ≤
      Real.exp (-((P.n0 * j : ℝ) * (C.g 3 (upperProjection z)).re)) :=
  signed_column_opening_bound hP C j h0 h1 D.column hD.column_upper
    (fun w hw => column_opening_phase_nonneg C hD (hD.column_upper hw) (subset_closure hw))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
