module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelRows
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelAnalytic
@[expose] public section
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

noncomputable def monomialInverse (w : Fin 9 → Fin 4 → ℂ → ℂ) (I : Fin 9) (z : ℂ) : Mat :=
  fun r a => if a = Ends.sheet I r then (w I r z)⁻¹ else 0

theorem monomialInverse_mul (w : Fin 9 → Fin 4 → ℂ → ℂ) (I : Fin 9) (z : ℂ)
    (hw : ∀ a, w I a z ≠ 0) : monomialInverse w I z*monomial w I z = 1 := by
  ext r a
  rw [mul_monomial]
  by_cases h : r = a
  · subst r
    simp [monomialInverse,hw,Matrix.one_apply]
  · have he : Ends.sheet I a ≠ Ends.sheet I r := fun hh => h ((Ends.sheet I).injective hh).symm
    simp [monomialInverse,he,Matrix.one_apply,h]

theorem monomial_unit (w : Fin 9 → Fin 4 → ℂ → ℂ) (I : Fin 9) (z : ℂ)
    (hw : ∀ a, w I a z ≠ 0) : IsUnit (monomial w I z) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have h := congrArg Matrix.det (monomialInverse_mul w I z hw)
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact (isUnit_iff_ne_zero.mpr (by intro hz; rw [hz,mul_zero] at h; exact zero_ne_one h))

theorem monomial_inv (w : Fin 9 → Fin 4 → ℂ → ℂ) (I : Fin 9) (z : ℂ)
    (hw : ∀ a, w I a z ≠ 0) : (monomial w I z)⁻¹ = monomialInverse w I z :=
  Matrix.inv_eq_left_inv (monomialInverse_mul w I z hw)

theorem monomial_analyticAt (w : Fin 9 → Fin 4 → ℂ → ℂ) (I : Fin 9) (z : ℂ)
    (hw : ∀ a, AnalyticAt ℂ (w I a) z) : AnalyticAt ℂ (monomial w I) z := by
  apply analyticAt_matrix_of_entries
  intro r a
  by_cases h : r = Ends.sheet I a
  · simpa only [monomial,h,ite_true] using hw a
  · simpa only [monomial,h,ite_false] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof


