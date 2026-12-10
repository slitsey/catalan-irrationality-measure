module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ModelCore

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Matrix
open scoped Matrix.Norms.Operator

theorem diagonal_inverse_two {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (!![a, 0; 0, b] : Mat2)⁻¹ = !![a⁻¹, 0; 0, b⁻¹] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

theorem dressed_band_transition (right : Bool) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (c d : ℂ) :
    (!![a, 0; 0, b] : Mat2)⁻¹ * bandSwap right * !![c, 0; 0, d] =
      if right then !![0, -d/a; c/b, 0] else !![0, d/a; -c/b, 0] := by
  rw [diagonal_inverse_two ha hb]
  cases right <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [bandSwap, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]

theorem dressed_gap_transition {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c d : ℂ) :
    (!![a, 0; 0, b] : Mat2)⁻¹ * !![c, 0; 0, d] = !![c/a, 0; 0, d/b] := by
  rw [diagonal_inverse_two ha hb]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]

theorem band_core_gauge_connection (right : Bool) (L U : Mat2) (hL : IsUnit L)
    (q : Mat2) :
    q * quarterTurn right * AiryProof.normalization * U =
      (q * AiryProof.normalization * L) * (L⁻¹ * bandSwap right * U) := by
  have hi := Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det _).mp hL)
  calc
    _ = q * (quarterTurn right * AiryProof.normalization) * U := by noncomm_ring
    _ = q * (AiryProof.normalization * bandSwap right) * U := by rw [quarterTurn_connection]
    _ = q * AiryProof.normalization * (L * L⁻¹) * bandSwap right * U := by rw [hi]; simp [Matrix.mul_assoc]
    _ = _ := by noncomm_ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
