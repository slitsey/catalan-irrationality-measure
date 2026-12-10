module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Entries
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization
@[expose] public section
set_option autoImplicit false
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def entryConjugate (A : Mat) : Mat := A.map (starRingEnd ℂ)

theorem entryConjugate_one : entryConjugate (1 : Mat) = 1 := by
  ext r a
  by_cases h : r = a <;> simp [entryConjugate,Matrix.one_apply,h]

theorem entryConjugate_mul (A B : Mat) : entryConjugate (A*B) = entryConjugate A*entryConjugate B := by
  exact Matrix.map_mul

theorem entryConjugate_sub (A B : Mat) : entryConjugate (A-B) = entryConjugate A-entryConjugate B := by
  ext r a
  simp [entryConjugate]

theorem entryConjugate_inv (A : Mat) (hA : IsUnit A) : entryConjugate A⁻¹ = (entryConjugate A)⁻¹ := by
  have hh := congrArg entryConjugate (Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hA))
  rw [entryConjugate_mul,entryConjugate_one] at hh
  exact (Matrix.inv_eq_right_inv hh).symm

theorem entryConjugate_norm_le (A : Mat) : ‖entryConjugate A‖ ≤ 4*‖A‖ := by
  apply LimitProof.matrix_norm_le (norm_nonneg A)
  intro r a
  simpa [entryConjugate] using Matrix.norm_apply_le_linfty_opNorm A r a

theorem inverse_conjugation (T A : Mat) (hT : IsUnit T) (hA : IsUnit A) :
    (T*A*T⁻¹)⁻¹ = T*A⁻¹*T⁻¹ := by
  apply Matrix.inv_eq_right_inv
  have hTi := Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det _).mp hT)
  have hAi := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  have hTj := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det _).mp hT)
  calc
    _ = T*A*(T⁻¹*T)*A⁻¹*T⁻¹ := by noncomm_ring
    _ = T*(A*A⁻¹)*T⁻¹ := by rw [hTi]; simp [Matrix.mul_assoc]
    _ = 1 := by rw [hAi,Matrix.mul_one,hTj]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
