module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.RootBound
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem quartic_coefficient_continuous {P : Parameters} (d : AlgebraicData P) (i : ℕ) :
    Continuous (fun z : ℂ => (d.GPolynomial z).coeff i) := by
  simp only [AlgebraicData.GPolynomial, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  unfold AlgebraicData.N2 AlgebraicData.N3 AlgebraicData.N4
  split_ifs <;> fun_prop

theorem quartic_coefficient_four {P : Parameters} (d : AlgebraicData P) (z : ℂ) :
    (d.GPolynomial z).coeff 4 = z ^ 3 * (z - 1) ^ 3 * (z + 1) := by
  simp only [AlgebraicData.GPolynomial, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

theorem quartic_roots_bounded {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {a : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham : a ≠ -1) :
    ∃ A > (0 : ℝ), ∀ᶠ z in 𝓝 a, ∀ w : ℂ, d.G w z = 0 → ‖w‖ ≤ A := by
  have hlead : (d.GPolynomial a).coeff 4 ≠ 0 := by
    rw [quartic_coefficient_four]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ (sub_ne_zero.mpr ha1)))
      (by intro hh; apply ham; linear_combination hh)
  have hd : ∀ᶠ z in 𝓝 a, (d.GPolynomial z).natDegree = 4 := by
    filter_upwards [isOpen_ne.mem_nhds ha0, isOpen_ne.mem_nhds ha1,
      isOpen_ne.mem_nhds ham] with z hz0 hz1 hzm
    exact h.degree z hz0 hz1 hzm
  exact polynomial_roots_locally_bounded (fun i hi => (quartic_coefficient_continuous d i).continuousAt) hlead hd

theorem zero_rescaling {P : Parameters} (d : AlgebraicData P) (w z : ℂ) :
    (d.zeroPolynomial z).eval (z * w) = z * d.G w z := by
  simp only [AlgebraicData.zeroPolynomial, AlgebraicData.G, AlgebraicData.GPolynomial,
    eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  ring

theorem one_rescaling {P : Parameters} (d : AlgebraicData P) (w z : ℂ) :
    (d.onePolynomial z).eval ((z - 1) * w) = (z - 1) * d.G w z := by
  simp only [AlgebraicData.onePolynomial, AlgebraicData.G, AlgebraicData.GPolynomial,
    eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  ring

theorem reciprocal_rescaling {P : Parameters} (d : AlgebraicData P) {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    (d.reciprocalPolynomial z).eval w⁻¹ = w⁻¹ ^ 4 * d.G w z := by
  simp only [AlgebraicData.reciprocalPolynomial, AlgebraicData.G, AlgebraicData.GPolynomial,
    eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  field_simp
  <;> ring

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
