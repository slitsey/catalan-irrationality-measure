module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Algebra

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Matrix

theorem det_one_add_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℂ) : (1 + vecMulVec u v).det = 1 + dotProduct v u := by
  let U : Matrix ι Unit ℂ := fun i _ => u i
  let V : Matrix Unit ι ℂ := fun _ j => v j
  have hUV : U * V = vecMulVec u v := by
    ext i j
    change (∑ _ : Unit, u i * v j) = u i * v j
    simp
  have hVU : (1 + V * U).det = 1 + dotProduct v u := by
    rw [Matrix.det_unique]
    change (1 : ℂ) + (∑ i, v i * u i) = 1 + dotProduct v u
    rfl
  rw [← hUV, Matrix.det_one_add_mul_comm, hVU]

theorem det_add_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M.det ≠ 0) (u v : ι → ℂ) :
    (M + vecMulVec u v).det = M.det * (1 + dotProduct v (M⁻¹ *ᵥ u)) := by
  have hfac : M + vecMulVec u v = M * (1 + vecMulVec (M⁻¹ *ᵥ u) v) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),
      Matrix.one_mulVec]
  rw [hfac, Matrix.det_mul, det_one_add_vecMulVec]

theorem step_T_cauchy_identity (u s : ℂ) (hu : u ≠ 0) (hus : u - s ≠ 0) :
    s / (u * (u - s)) = 1 / (u - s) - 1 / u := by
  field_simp
  ring

theorem step_T₁_cauchy_identity (u s : ℂ) (hs : s - 1 ≠ 0) (hus : u - s ≠ 0) :
    (u - 1) / ((s - 1) * (u - s)) = 1 / (s - 1) + 1 / (u - s) := by
  field_simp
  ring

#print axioms det_add_vecMulVec

end CatalanCore.Uniform.Decay.Machine.RH.Beta
