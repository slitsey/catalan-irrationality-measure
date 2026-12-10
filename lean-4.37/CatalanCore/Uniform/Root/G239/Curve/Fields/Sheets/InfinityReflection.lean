module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.InfinityPolynomial
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.NodePolynomials

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric
open AlgebraicData

noncomputable def originalCoefficients {P : Parameters} (d : AlgebraicData P) (z : ℂ) : Fin 5 → ℂ :=
  ![d.N4 z, -d.N3 z, quadraticCoefficient d z, cubicCoefficient P z, leadingCoefficient z]

theorem infinity_coefficient_inversion {P : Parameters} (d : AlgebraicData P) {u : ℂ}
    (hu : u ≠ 0) (i : Fin 5) :
    (infinityCoefficients d i).eval u = u ^ (3 + (i : ℕ)) * originalCoefficients d u⁻¹ i := by
  fin_cases i <;>
    simp [infinityCoefficients, originalCoefficients, leadingCoefficient, cubicCoefficient,
      quadraticCoefficient, N2, N3, N4, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    <;> norm_num <;> field_simp <;> ring

theorem infinityDiscriminant_inversion {P : Parameters} (d : AlgebraicData P) {u : ℂ} (hu : u ≠ 0) :
    (infinityDiscriminant d).eval u = u ^ 30 * d.discValue u⁻¹ := by
  have he : (infinityDiscriminant d).eval u = quarticDiscriminant
      ((infinityCoefficients d 4).eval u) ((infinityCoefficients d 3).eval u)
      ((infinityCoefficients d 2).eval u) ((infinityCoefficients d 1).eval u)
      ((infinityCoefficients d 0).eval u) := by
    simp only [infinityDiscriminant, quarticDiscriminant, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat]
  rw [he]
  simp_rw [infinity_coefficient_inversion d hu]
  change quarticDiscriminant (u ^ 7 * leadingCoefficient u⁻¹) (u ^ 6 * cubicCoefficient P u⁻¹)
    (u ^ 5 * quadraticCoefficient d u⁻¹) (u ^ 4 * (-d.N3 u⁻¹)) (u ^ 3 * d.N4 u⁻¹) = _
  have hscale := discriminant_scale
    (leadingCoefficient u⁻¹ * u ^ 4) (cubicCoefficient P u⁻¹ * u ^ 3)
    (quadraticCoefficient d u⁻¹ * u ^ 2) ((-d.N3 u⁻¹) * u) (d.N4 u⁻¹) (u ^ 3)
  have hvar := discriminant_scale_variable (leadingCoefficient u⁻¹) (cubicCoefficient P u⁻¹)
    (quadraticCoefficient d u⁻¹) (-d.N3 u⁻¹) (d.N4 u⁻¹) u
  have hscale' : quarticDiscriminant (u ^ 7 * leadingCoefficient u⁻¹) (u ^ 6 * cubicCoefficient P u⁻¹)
      (u ^ 5 * quadraticCoefficient d u⁻¹) (u ^ 4 * (-d.N3 u⁻¹)) (u ^ 3 * d.N4 u⁻¹) =
      (u ^ 3) ^ 6 * quarticDiscriminant (leadingCoefficient u⁻¹ * u ^ 4)
        (cubicCoefficient P u⁻¹ * u ^ 3) (quadraticCoefficient d u⁻¹ * u ^ 2)
        ((-d.N3 u⁻¹) * u) (d.N4 u⁻¹) := by
    convert hscale using 1 <;> congr 1 <;> ring
  rw [hscale', hvar]
  dsimp only [discValue, leadingCoefficient, cubicCoefficient, quadraticCoefficient]
  ring

theorem reflect_eval_inversion (p : ℂ[X]) {N : ℕ} (hN : p.natDegree ≤ N) {u : ℂ} (hu : u ≠ 0) :
    (Polynomial.reflect N p).eval u = u ^ N * p.eval u⁻¹ := by
  letI : Invertible u⁻¹ := invertibleOfNonzero (inv_ne_zero hu)
  have hh := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) u⁻¹ N p hN
  simp only [invOf_eq_inv, inv_inv, Polynomial.eval₂_id] at hh
  calc
    _ = (Polynomial.reflect N p).eval u * (u⁻¹ ^ N * u ^ N) := by simp [← mul_pow, hu]
    _ = p.eval u⁻¹ * u ^ N := by rw [← mul_assoc, hh]
    _ = _ := mul_comm _ _

theorem infinityDiscriminant_reflect {P : Parameters} (d : AlgebraicData P) :
    infinityDiscriminant d = (1 - X) ^ 6 * (1 + X) * Polynomial.reflect 17 d.deltaPolynomial := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : Set.Infinite {u : ℂ | u ≠ 0} := by
    have he : (Set.univ \ {0} : Set ℂ) = {u : ℂ | u ≠ 0} := by
      ext u
      simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and, Set.mem_setOf_eq]
    rw [← he]
    exact (Set.infinite_univ : Set.Infinite (Set.univ : Set ℂ)).diff (Set.finite_singleton 0)
  apply hinf.mono
  intro u hu
  change u ≠ 0 at hu
  change (infinityDiscriminant d).eval u = ((1 - X) ^ 6 * (1 + X) * Polynomial.reflect 17 d.deltaPolynomial).eval u
  rw [infinityDiscriminant_inversion d hu, discValue_factor]
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
  rw [reflect_eval_inversion _ (delta_degree_seventeen d) hu]
  field_simp <;> ring

#print axioms infinityDiscriminant_reflect

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
