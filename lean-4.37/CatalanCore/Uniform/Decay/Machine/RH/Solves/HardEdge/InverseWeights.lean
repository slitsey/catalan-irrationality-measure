module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Inverse

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix
open scoped Matrix.Norms.Operator

theorem activeWeight_inverse (p : Beta.Tuple) {d z : ℂ} (hd : d ≠ 0) :
    (activeWeight p d z)⁻¹ = !![(Beta.z₂ z ^ p.g)⁻¹, 0; 0, d⁻¹] := by
  apply Matrix.inv_eq_left_inv
  have hq : Beta.z₂ z ^ p.g ≠ 0 := zpow_ne_zero _ (Solves.z₂_ne_zero z)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [activeWeight, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hq, hd]

theorem spectatorWeight_inverse (p : Beta.Tuple) {z : ℂ} (hs : Beta.sq z ≠ 0) :
    (spectatorWeight p z)⁻¹ = Matrix.diagonal
      (![1, (Beta.sq z * Beta.z₂ z ^ (-p.g))⁻¹, 1, 1] : Fin 4 → ℂ) := by
  apply Matrix.inv_eq_left_inv
  have hq : Beta.z₂ z ^ (-p.g) ≠ 0 := zpow_ne_zero _ (Solves.z₂_ne_zero z)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spectatorWeight, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply, Matrix.one_apply, hs, hq] <;>
    field_simp [hs, zpow_ne_zero _ (Solves.z₂_ne_zero z)] <;> ring

noncomputable def inverseCore (p : Beta.Tuple) (A : Mat2) (d z : ℂ) : Mat :=
  !![(Beta.z₂ z ^ p.g)⁻¹ * A 0 0, 0, (Beta.z₂ z ^ p.g)⁻¹ * A 0 1, 0;
     0, (Beta.sq z * Beta.z₂ z ^ (-p.g))⁻¹, 0, 0;
     d⁻¹ * A 1 0, 0, d⁻¹ * A 1 1, 0;
     0, 0, 0, 1]

/-- The spectator inverse appears in its own row and never multiplies an active inverse-root entry. -/
theorem rawFrame_inverse_core (p : Beta.Tuple) {m w d z : ℂ} (E : Mat)
    (hm : m ≠ 0) (hw : w ≠ 0) (hd : d ≠ 0) (hs : Beta.sq z ≠ 0) :
    (rawFrame p m w d E z)⁻¹ =
      decouple (Beta.z₂ z ^ (2 * p.g)) * inverseCore p ((scaledEdge m w)⁻¹) d z * E⁻¹ := by
  rw [rawFrame_inverse p E hm hw hd, activeWeight_inverse p hd, spectatorWeight_inverse p hs]
  have he : Matrix.diagonal (![1, (Beta.sq z * Beta.z₂ z ^ (-p.g))⁻¹, 1, 1] : Fin 4 → ℂ) *
      embed02 (!![(Beta.z₂ z ^ p.g)⁻¹, 0; 0, d⁻¹] * (scaledEdge m w)⁻¹) =
      inverseCore p ((scaledEdge m w)⁻¹) d z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [inverseCore, embed02, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_succ, Matrix.diagonal_apply]
  rw [Matrix.mul_assoc (decouple _), he]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

