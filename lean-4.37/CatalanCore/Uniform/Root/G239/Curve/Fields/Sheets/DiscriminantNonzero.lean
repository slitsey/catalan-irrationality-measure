module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.DiscriminantZeros
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Local

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Polynomial CatalanMeasure.Parametric
open AlgebraicData

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem discriminant_four_roots {R : Type*} [CommRing R] (a r s t u : R) :
    quarticDiscriminant a (-a*(r+s+t+u))
      (a*(r*s+r*t+r*u+s*t+s*u+t*u))
      (-a*(r*s*t+r*s*u+r*t*u+s*t*u)) (a*r*s*t*u) =
    a^6*((r-s)*(r-t)*(r-u)*(s-t)*(s-u)*(t-u))^2 := by
  unfold quarticDiscriminant
  ring

theorem quartic_product_expansion (a r s t u : ℂ) :
    C a * ((X-C r)*(X-C s)*(X-C t)*(X-C u)) =
      C a * X^4 + C (-a*(r+s+t+u)) * X^3 +
      C (a*(r*s+r*t+r*u+s*t+s*u+t*u)) * X^2 +
      C (-a*(r*s*t+r*s*u+r*t*u+s*t*u)) * X + C (a*r*s*t*u) := by
  simp only [map_add, map_mul, map_neg]
  ring

theorem familyDiscriminant_nonzero_of_separable (c : Fin 5 → ℂ[X]) (z : ℂ)
    (hdeg : (quarticFamily c z).natDegree = 4)
    (hsep : (quarticFamily c z).Separable) : (familyDiscriminant c).eval z ≠ 0 := by
  classical
  let p := quarticFamily c z
  have hcard : p.roots.toFinset.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree, hdeg]
  let E := p.roots.toFinset.equivFinOfCardEq hcard
  let r : Fin 4 → ℂ := fun i => E.symm i
  have hr : Function.Injective r := Subtype.val_injective.comp E.symm.injective
  let S : Finset ℂ := Finset.univ.image r
  have hS : S.card = 4 := by rw [Finset.card_image_of_injective _ hr]; simp
  have hSn : ∀ y ∈ S, p.eval y = 0 := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact (mem_roots hsep.ne_zero).mp (Multiset.mem_toFinset.mp (E.symm i).property)
  have heq := roots_eq_of_natDegree_le_card_of_ne_zero hSn (by rw [hdeg, hS]) hsep.ne_zero
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))
  rw [heq] at hfac
  change C p.leadingCoeff * S.prod (fun v => X-C v) = p at hfac
  rw [Finset.prod_image (fun i _ j _ hij => hr hij)] at hfac
  simp [Fin.prod_univ_succ] at hfac
  have hfac' : C p.leadingCoeff * ((X-C (r 0))*(X-C (r 1))*(X-C (r 2))*(X-C (r 3))) = p := by
    convert hfac using 1 <;> ring
  clear hfac
  rw [quartic_product_expansion] at hfac'
  conv_rhs at hfac' => unfold p quarticFamily
  have ha := congrArg (fun q : ℂ[X] => q.coeff 4) hfac'
  have hb := congrArg (fun q : ℂ[X] => q.coeff 3) hfac'
  have hc := congrArg (fun q : ℂ[X] => q.coeff 2) hfac'
  have hd := congrArg (fun q : ℂ[X] => q.coeff 1) hfac'
  have he := congrArg (fun q : ℂ[X] => q.coeff 0) hfac'
  norm_num only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true, ite_false, add_zero, zero_add] at ha hb hc hd he
  simp only [familyDiscriminant, quarticDiscriminant, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat]
  change quarticDiscriminant (c 4 |>.eval z) (c 3 |>.eval z) (c 2 |>.eval z)
    (c 1 |>.eval z) (c 0 |>.eval z) ≠ 0
  rw [← ha, ← hb, ← hc, ← hd, ← he, discriminant_four_roots]
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hsep.ne_zero))
    (pow_ne_zero _ (by
      repeat' apply mul_ne_zero
      all_goals exact sub_ne_zero.mpr (hr.ne (by decide))))

#print axioms familyDiscriminant_nonzero_of_separable

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets




