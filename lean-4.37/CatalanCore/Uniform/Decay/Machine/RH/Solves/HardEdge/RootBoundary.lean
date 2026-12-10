module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootAlgebra
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootFactor

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology

noncomputable def contourRoot (left : Bool) (z : ℂ) : ℂ :=
  if left then Beta.negativeSq z else Beta.cutSq z

theorem contourRoot_square (left : Bool) (z : ℂ) : contourRoot left z ^ 2 = z ^ 2 - 1 :=
  continued_sq_squared left z

theorem contourRoot_faces (left : Bool) (z : ℂ) :
    (0 < z.im → Beta.sq z = contourRoot left z) ∧
    (z.im < 0 → Beta.sq z = if left then contourRoot left z else -contourRoot left z) := by
  cases left
  · exact ⟨Beta.sq_upper z, Beta.sq_lower z⟩
  · exact ⟨Beta.sq_eq_negativeSq_upper z, Beta.sq_eq_negativeSq_lower z⟩

theorem contourRoot_analyticAt (left : Bool) {x : ℝ}
    (hx : if left then x < -1 else -1 < x ∧ x < 0) :
    AnalyticAt ℂ (contourRoot left) (x : ℂ) := by
  cases left
  · exact Beta.analyticAt_cutSq ⟨hx.1, lt_trans hx.2 (by norm_num)⟩
  · exact Beta.analyticAt_negativeSq hx

theorem contourRoot_sum_ne (left : Bool) (z : ℂ) : z + contourRoot left z ≠ 0 :=
  root_sum_ne (contourRoot_square left z)

theorem contourRoot_reciprocal (left : Bool) (z : ℂ) :
    z - contourRoot left z = (z + contourRoot left z)⁻¹ := by
  have he : (z - contourRoot left z) * (z + contourRoot left z) = 1 := by
    linear_combination -(contourRoot_square left z)
  calc
    _ = (z - contourRoot left z) * ((z + contourRoot left z) * (z + contourRoot left z)⁻¹) := by
      rw [mul_inv_cancel₀ (contourRoot_sum_ne left z), mul_one]
    _ = _ := by rw [← mul_assoc, he, one_mul]

theorem rootCoefficient_analyticAt_real {x : ℝ} (hx : x < 0) :
    AnalyticAt ℂ rootCoefficient (x : ℂ) := by
  have hs : 1 - (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simp; linarith)
  have hh := Beta.analyticAt_sqrt_comp (x := (x : ℂ)) (f := fun z : ℂ => 1 - z)
    (analyticAt_const.fun_sub analyticAt_id) hs
  have hr : AnalyticAt ℂ (fun z : ℂ => (1 - z) ^ (1 / 2 : ℂ)) (x : ℂ) := by
    simpa only [Complex.sqrt, ← one_div] using hh
  exact analyticAt_const.fun_mul hr

theorem rootCoefficient_ne_of_ne_one {z : ℂ} (hz : z ≠ 1) : rootCoefficient z ≠ 0 := by
  apply mul_ne_zero Complex.I_ne_zero
  apply Complex.cpow_ne_zero_iff.mpr
  left
  exact sub_ne_zero.mpr (Ne.symm hz)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
