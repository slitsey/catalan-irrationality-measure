module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.NodePolynomials

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric
open AlgebraicData

attribute [local fun_prop] analyticAt_fst analyticAt_snd

noncomputable def nodeBlowup {P : Parameters} (d : AlgebraicData P) (z y : ℂ) (p : ℂ × ℂ) : ℂ :=
  (Polynomial.taylor z (d.GAsTPolynomial y)).divX.divX.eval p.1 +
    (Polynomial.taylor z (GyAsTPolynomial d y)).divX.eval p.1 * p.2 +
    (6 * leadingCoefficient (z + p.1) * y ^ 2 + 3 * cubicCoefficient P (z + p.1) * y +
      quadraticCoefficient d (z + p.1)) * p.2 ^ 2 +
    p.1 * (4 * leadingCoefficient (z + p.1) * y + cubicCoefficient P (z + p.1)) * p.2 ^ 3 +
    p.1 ^ 2 * leadingCoefficient (z + p.1) * p.2 ^ 4

theorem nodeBlowup_analytic {P : Parameters} (d : AlgebraicData P) (z y : ℂ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (nodeBlowup d z y) p := by
  have h0 : AnalyticAt ℂ (fun q : ℂ × ℂ =>
      (Polynomial.taylor z (d.GAsTPolynomial y)).divX.divX.eval q.1) p :=
    ((Polynomial.taylor z (d.GAsTPolynomial y)).divX.divX.differentiable.analyticAt p.1).comp analyticAt_fst
  have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ =>
      (Polynomial.taylor z (GyAsTPolynomial d y)).divX.eval q.1) p :=
    ((Polynomial.taylor z (GyAsTPolynomial d y)).divX.differentiable.analyticAt p.1).comp analyticAt_fst
  change AnalyticAt ℂ (fun q : ℂ × ℂ =>
    (Polynomial.taylor z (d.GAsTPolynomial y)).divX.divX.eval q.1 +
      (Polynomial.taylor z (GyAsTPolynomial d y)).divX.eval q.1 * q.2 +
      (6 * leadingCoefficient (z + q.1) * y ^ 2 + 3 * cubicCoefficient P (z + q.1) * y +
        quadraticCoefficient d (z + q.1)) * q.2 ^ 2 +
      q.1 * (4 * leadingCoefficient (z + q.1) * y + cubicCoefficient P (z + q.1)) * q.2 ^ 3 +
      q.1 ^ 2 * leadingCoefficient (z + q.1) * q.2 ^ 4) p
  unfold leadingCoefficient cubicCoefficient quadraticCoefficient AlgebraicData.N2
  fun_prop

theorem nodeBlowup_identity {P : Parameters} (d : AlgebraicData P) {z y : ℂ}
    (hG : d.G y z = 0) (hGy : d.Gy y z = 0) (hGt : d.Gt y z = 0) (t v : ℂ) :
    d.G (y + t * v) (z + t) = t ^ 2 * nodeBlowup d z y (t, v) := by
  have h0 := polynomial_taylor_double (d.GAsTPolynomial y) z
    ((GAsTPolynomial_eval d y z).trans hG) ((Gt_polynomial d y z).symm.trans hGt) t
  have h1 := polynomial_taylor_simple (GyAsTPolynomial d y) z
    ((GyAsTPolynomial_eval d y z).trans hGy) t
  have he := quartic_y_expansion d y (z + t) (t * v)
  rw [← GAsTPolynomial_eval d y (z + t), h0, ← GyAsTPolynomial_eval d y (z + t), h1] at he
  rw [he]
  dsimp only [nodeBlowup]
  ring

theorem nodeBlowup_tangent {P : Parameters} (d : AlgebraicData P) (z y v : ℂ) :
    2 * nodeBlowup d z y (0, v) = d.Gtt y z + 2 * d.Gyt y z * v + d.Gyy y z * v ^ 2 := by
  have h0 := polynomial_taylor_second (d.GAsTPolynomial y) z
  rw [← Gtt_polynomial d y z] at h0
  have h1 : (Polynomial.taylor z (GyAsTPolynomial d y)).divX.eval 0 = d.Gyt y z := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
    norm_num only [Nat.zero_add]
    rw [Polynomial.taylor_coeff_one, Gyt_polynomial]
  have h2 := Gyy_formula d y z
  dsimp only [nodeBlowup]
  simp only [add_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0)]
  linear_combination h0 + 2 * v * h1 - v ^ 2 * h2

#print axioms nodeBlowup_identity
#print axioms nodeBlowup_tangent

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
