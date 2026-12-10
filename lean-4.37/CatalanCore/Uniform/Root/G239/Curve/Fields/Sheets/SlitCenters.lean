module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.SlitAgreement

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Set Complex Metric

theorem exists_slit_centers {w : ℂ} (hw : 0 < w.im) {R : ℝ} (hR : 0 < R) :
    ∃ a b : ℂ, 0 < a.im ∧ 0 < b.im ∧ a.re = w.re ∧ b.re = w.re ∧
      a.im < w.im ∧ w.im < b.im ∧ a ∈ ball w R ∧ b ∈ ball w R := by
  let ε : ℝ := min (R/2) (w.im/2)
  have he : 0 < ε := lt_min (half_pos hR) (half_pos hw)
  have heR : ε < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hew : ε < w.im := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let a : ℂ := w-(ε : ℂ)*I
  let b : ℂ := w+(ε : ℂ)*I
  have hai : a.im=w.im-ε := by simp [a,Complex.mul_im]
  have hbi : b.im=w.im+ε := by simp [b,Complex.mul_im]
  refine ⟨a,b,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hai]; linarith
  · rw [hbi]; linarith
  · simp [a,Complex.mul_re]
  · simp [b,Complex.mul_re]
  · rw [hai]; linarith
  · rw [hbi]; linarith
  · rw [mem_ball,dist_eq_norm]
    have hh : a-w = -((ε : ℂ)*I) := by dsimp [a]; ring
    rw [hh,norm_neg,norm_mul,Complex.norm_real,Complex.norm_I,Real.norm_of_nonneg he.le,mul_one]
    exact heR
  · rw [mem_ball,dist_eq_norm]
    have hh : b-w = (ε : ℂ)*I := by dsimp [b]; ring
    rw [hh,norm_mul,Complex.norm_real,Complex.norm_I,Real.norm_of_nonneg he.le,mul_one]
    exact heR

#print axioms exists_slit_centers

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
