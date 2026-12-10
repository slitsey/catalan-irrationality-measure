module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RawFrame

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

theorem embed02_inverse {A : Mat2} (hA : IsUnit A) :
    (embed02 A)⁻¹ = embed02 A⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← embed02_mul, Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hA), embed02_one]

theorem decoupleInverse_inverse {c : ℂ} (hc : c ≠ 0) :
    (decoupleInverse c)⁻¹ = decouple c := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [decouple, decoupleInverse, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    field_simp <;> ring

/-- The physical inverse keeps the bounded active inverse row in sheet two. -/
theorem rawFrame_inverse (p : Beta.Tuple) {m w d z : ℂ} (E : Mat)
    (hm : m ≠ 0) (hw : w ≠ 0) (hd : d ≠ 0) :
    (rawFrame p m w d E z)⁻¹ =
      decouple (Beta.z₂ z ^ (2 * p.g)) * (spectatorWeight p z)⁻¹ *
        embed02 ((activeWeight p d z)⁻¹ * (scaledEdge m w)⁻¹) * E⁻¹ := by
  simp only [rawFrame, Matrix.mul_inv_rev]
  rw [decoupleInverse_inverse (zpow_ne_zero _ (Solves.z₂_ne_zero z)),
    embed02_inverse ((scaledEdge_unit hm hw).mul (activeWeight_unit p hd)), Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
