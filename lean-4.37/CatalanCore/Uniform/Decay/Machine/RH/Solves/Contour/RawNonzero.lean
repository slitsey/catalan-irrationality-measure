module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawNorms
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Nonzero
@[expose] public section
set_option autoImplicit false
open Complex
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem rowProduct_ne_zero (p : Beta.Tuple) {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    rowProduct p z ≠ 0 := by
  have hA := Weights.one_sub_inv_ne_zero hz h1
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (Beta.z₂_ne_zero z)) (zpow_ne_zero _ hA)) (zpow_ne_zero _ hz)

theorem rawRowWeight_ne_zero (p : Beta.Tuple) {t z : ℂ} (ht : t ≠ 0) (right : Bool)
    (hz : z ≠ 0) (h1 : z ≠ 1) (hm : z ≠ -1) : rawRowWeight p t right z ≠ 0 := by
  rw [rawRowWeight_product]
  apply mul_ne_zero _ (rowProduct_ne_zero p hz h1)
  apply div_ne_zero _ (Weights.sq_ne_zero h1 hm)
  apply mul_ne_zero
  · exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
  · cases right <;> simp [ht]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
