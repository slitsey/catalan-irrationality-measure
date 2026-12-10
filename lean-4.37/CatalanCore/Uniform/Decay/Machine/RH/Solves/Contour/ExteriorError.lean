module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorNormalization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.LensReduction
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
attribute [local instance] Classical.propDecidable

theorem outer_single_entry {P : Parameters} (C : Curve P) (j : ℕ) (x : ℝ) (r a : Fin 4) (v : ℂ) :
    outerSide C j false x * single r a v * (outerSide C j true x)⁻¹ =
      single r a (outerSide C j false x r r*v*(outerSide C j true x a a)⁻¹) := by
  let d : Fin 4 → ℂ := fun a => outerSide C j false x a a
  let e : Fin 4 → ℂ := fun a => outerSide C j true x a a
  have hd : diagonal d = outerSide C j false x := by simp only [d,outerSide,Matrix.diagonal_apply_eq]
  have he : diagonal e = outerSide C j true x := by simp only [e,outerSide,Matrix.diagonal_apply_eq]
  have hh := sandwich_single d e (outerSide_entry_ne_zero C j true x) r a v
  rw [hd,he] at hh
  exact hh

theorem exterior_error {P : Parameters} (C : Curve P) (D : Lenses) (j : ℕ) (t k : ℂ)
    (o : Offset P) (I : Fin 9) (hI : I = 0 ∨ I = 6 ∨ I = 8)
    {x : ℝ} (hx : x ∈ C.interval I) (hxext : x < -1 ∨ 1 < x) (a b : ℂ)
    (hJ : Beta.jump (Beta.tuple P j o) t k x x = 1+single 0 2 a+single 1 2 b) :
    jump C D j t k o I x-model P C j t o I x =
      single 0 2 (outerSide C j false x 0 0*a*(outerSide C j true x 2 2)⁻¹) +
      single 1 2 (outerSide C j false x 1 1*
        (b-(Beta.z₂ x^(2*(Beta.tuple P j o).g)*
          (if (x : ℂ) ∈ D.left then 1 else if (x : ℂ) ∈ D.right then k else 0))*a)*
        (outerSide C j true x 2 2)⁻¹) := by
  have h1 : I ≠ 1 := by rcases hI with rfl | rfl | rfl <;> norm_num
  have h4 : I ≠ 4 := by rcases hI with rfl | rfl | rfl <;> norm_num
  have h7 : I ≠ 7 := by rcases hI with rfl | rfl | rfl <;> norm_num
  have hc := exterior_core D j t k o I h1 h4 h7 x hxext a b hJ
  have hh : jump C D j t k o I x = outerSide C j false x *
      ((lensSide P D j t k o I false x)⁻¹ * Beta.jump (Beta.tuple P j o) t k x x * lensSide P D j t k o I true x)*
      (outerSide C j true x)⁻¹ := by simp only [jump,Matrix.mul_assoc]
  rw [hh,hc,Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,Matrix.mul_one,
    exterior_identity_normalization C j t o I hI hx,outer_single_entry,outer_single_entry]
  abel

theorem exterior_second_norm {P : Parameters} (C : Curve P) (j : ℕ) (x : ℝ) (q R α : ℂ) :
    ‖outerSide C j false x 1 1*(q*R*α)*(outerSide C j true x 2 2)⁻¹‖ =
      ‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 2 x))*R‖ *
      ‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 x)-C.g 0 x))*q‖ * ‖α‖ := by
  have hcoeff : outerSide C j false x 1 1*(q*R*α)*(outerSide C j true x 2 2)⁻¹ =
      freePhase C j*Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 x)-C.g 2 x))*(q*R*α) := by
    simp [outerSide,mul_sub,Complex.exp_sub,div_eq_mul_inv]
    ring
  have he : ‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 x)-C.g 2 x))‖ =
      ‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 2 x))‖ *
      ‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 x)-C.g 0 x))‖ := by
    simp only [Complex.norm_exp,← Real.exp_add]
    congr 1
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.star_def,Complex.conj_re,mul_zero,sub_zero]
    ring
  rw [hcoeff]
  simp only [norm_mul,freePhase_norm,one_mul,he]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
