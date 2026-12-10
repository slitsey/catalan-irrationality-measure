module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.DiscriminantSecond

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Polynomial

noncomputable def translatedCoefficients (c : Fin 5 → ℂ[X]) (y : ℂ) : Fin 5 → ℂ[X] :=
  ![familySlice c y, 4*c 4*C (y^3)+3*c 3*C (y^2)+2*c 2*C y+c 1,
    6*c 4*C (y^2)+3*c 3*C y+c 2, 4*c 4*C y+c 3, c 4]

theorem translated_family_eval (c : Fin 5 → ℂ[X]) (y z r : ℂ) :
    (quarticFamily (translatedCoefficients c y) z).eval r = (quarticFamily c z).eval (y+r) := by
  simp [quarticFamily_eval, translatedCoefficients, familySlice,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  ring

theorem translated_discriminant (c : Fin 5 → ℂ[X]) (y : ℂ) :
    familyDiscriminant (translatedCoefficients c y) = familyDiscriminant c := by
  simp only [familyDiscriminant, translatedCoefficients, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.head_cons, familySlice]
  have ht := discriminant_translation (c 4) (c 3) (c 2) (c 1) (c 0) (C y)
  convert ht.symm using 1 <;> simp only [map_pow] <;> congr 1 <;> ring

theorem quadratic_discriminant_of_multiple {R : Type*} [CommRing R] (A B C r : R)
    (hq : A*r^2+B*r+C=0) (hd : 2*A*r+B=0) : B^2-4*A*C=0 := by
  linear_combination (2*A*r+B)*hd-4*A*hq

theorem other_multiple_root_forces_quadratic_discriminant (A B C r : ℂ) (hr : r ≠ 0)
    (h0 : A*r^4+B*r^3+C*r^2=0) (h1 : 4*A*r^3+3*B*r^2+2*C*r=0) :
    B^2-4*A*C=0 := by
  have hq : A*r^2+B*r+C=0 := by
    apply (mul_eq_zero.mp (show r^2*(A*r^2+B*r+C)=0 by linear_combination h0)).resolve_left
    exact pow_ne_zero _ hr
  have hder : 2*A*r+B=0 := by
    apply (mul_eq_zero.mp (show r^2*(2*A*r+B)=0 by linear_combination h1-2*r*hq)).resolve_left
    exact pow_ne_zero _ hr
  exact quadratic_discriminant_of_multiple A B C r hq hder

#print axioms translated_discriminant
#print axioms other_multiple_root_forces_quadratic_discriminant

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
