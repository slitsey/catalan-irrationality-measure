module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawNorms
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Roots
@[expose] public section
set_option autoImplicit false
open Complex
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
open Seams

theorem upperSqrt_star (z : ℂ) : Weights.upperSqrt (star z) = Weights.upperSqrt z := by
  simp [Weights.upperSqrt,Complex.star_def]

theorem upperSq_star (z : ℂ) : Weights.upperSq (star z) = Weights.upperSq z := by
  have hm : star z-1 = star (z-1) := by simp
  have hp : star z+1 = star (z+1) := by simp
  rw [Weights.upperSq,hm,hp,upperSqrt_star,upperSqrt_star]
  rfl

theorem sq_star_nonreal {z : ℂ} (hz : z.im ≠ 0) : Beta.sq (star z) = star (Beta.sq z) := by
  rw [Weights.sq_eq_upperSq (star z),Weights.sq_eq_upperSq z,upperSq_star]
  rcases lt_or_gt_of_ne hz with hn | hp
  · have hs : 0 ≤ (star z).im := by simpa using neg_nonneg.mpr hn.le
    simp only [hs,ite_true,not_le.mpr hn,ite_false,star_star]
  · have hs : ¬0 ≤ (star z).im := by simp only [Complex.star_def,Complex.conj_im]; linarith
    simp only [hs,ite_false,hp.le,ite_true]

theorem z₂_star_nonreal {z : ℂ} (hz : z.im ≠ 0) : Beta.z₂ (star z) = star (Beta.z₂ z) := by
  simp only [Beta.z₂,sq_star_nonreal hz,star_add]

theorem rowProduct_star_nonreal (p : Beta.Tuple) {z : ℂ} (hz : z.im ≠ 0) :
    rowProduct p (star z) = star (rowProduct p z) := by
  simp only [rowProduct,z₂_star_nonreal hz,star_mul,star_zpow₀,star_sub,star_one,star_div₀]
  <;> ring

theorem columnProduct_star (p : Beta.Tuple) (z : ℂ) : columnProduct p (star z) = star (columnProduct p z) := by
  simp only [columnProduct,star_mul,star_zpow₀,star_sub,star_one]
  <;> ring

theorem rawRowWeight_star_nonreal (p : Beta.Tuple) (t : ℂ) (right : Bool) {z : ℂ} (hz : z.im ≠ 0) :
    rawRowWeight p (star t) right (star z) = -star (rawRowWeight p t right z) := by
  rw [rawRowWeight_product,rawRowWeight_product,rowProduct_star_nonreal p hz,sq_star_nonreal hz]
  cases right <;> simp [Complex.star_def] <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

