module

public import CatalanCore.Uniform.Root.G239.Curve.Coefficients

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Polynomial CatalanMeasure.Parametric

/-- At fixed first parameter, the quartic depends affinely on the remaining three. -/
theorem quartic_parameter_difference {P : Parameters} (d e : AlgebraicData P)
    (h0 : d.v 0 = e.v 0) (y z : ℂ) :
    d.G y z-e.G y z =
      ((d.v 1-e.v 1 : ℝ) : ℂ)*((AlgebraicData.a3 P : ℂ)-z*(z-1)*y)+
      ((d.v 2-e.v 2 : ℝ) : ℂ)*((AlgebraicData.a3 P : ℂ)-
        (AlgebraicData.beta P : ℂ)*z^2-(z^3-z)*y)+
      ((d.v 3-e.v 3 : ℝ) : ℂ)*z := by
  simp only [AlgebraicData.G,AlgebraicData.GPolynomial,Polynomial.eval_add,
    Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
    Polynomial.eval_X,AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,
    AlgebraicData.A1,AlgebraicData.B1,AlgebraicData.C0,AlgebraicData.C2]
  rw [h0]
  push_cast
  ring

theorem quartic_parameter_difference_add {P : Parameters} (d e : AlgebraicData P)
    (h0 : d.v 0 = e.v 0) (y u z : ℂ) :
    d.G (y+u) z-e.G (y+u) z = d.G y z-e.G y z-
      (((d.v 1-e.v 1 : ℝ) : ℂ)*z*(z-1)+
        ((d.v 2-e.v 2 : ℝ) : ℂ)*(z^3-z))*u := by
  rw [quartic_parameter_difference d e h0,quartic_parameter_difference d e h0]
  ring

theorem quartic_parameter_bound {P : Parameters} (d e : AlgebraicData P)
    (h0 : d.v 0 = e.v 0) {y z : ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hδ : ∀ i : Fin 4, i ≠ 0 → |d.v i-e.v i| ≤ ε)
    (hz : ‖z‖ ≤ 4) (hy : ‖y‖ ≤ 3/2)
    (ha : ‖(AlgebraicData.a3 P : ℂ)‖ ≤ 3/2)
    (hb : ‖(AlgebraicData.beta P : ℂ)‖ ≤ 5/4) :
    ‖d.G y z-e.G y z‖ ≤ 160*ε := by
  have hzm : ‖z-1‖ ≤ 5 := by
    have h := norm_sub_le z (1 : ℂ)
    norm_num at h
    linarith
  have hz2 : ‖z^2‖ ≤ 16 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have hz3 : ‖z^3‖ ≤ 64 := by rw [norm_pow]; nlinarith [sq_nonneg (‖z‖-4),norm_nonneg z]
  have hz3s : ‖z^3-z‖ ≤ 68 := (norm_sub_le _ _).trans (by linarith)
  have hδ' (i : Fin 4) (hi : i ≠ 0) : ‖((d.v i-e.v i : ℝ) : ℂ)‖ ≤ ε := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hδ i hi
  have hA : ‖(AlgebraicData.a3 P : ℂ)-z*(z-1)*y‖ ≤ 63/2 := by
    calc
      _ ≤ ‖(AlgebraicData.a3 P : ℂ)‖+‖z*(z-1)*y‖ := norm_sub_le _ _
      _ = ‖(AlgebraicData.a3 P : ℂ)‖+‖z‖*‖z-1‖*‖y‖ := by simp only [norm_mul]
      _ ≤ 3/2+4*5*(3/2) := by gcongr
      _ = _ := by norm_num
  have hB : ‖(AlgebraicData.a3 P : ℂ)-(AlgebraicData.beta P : ℂ)*z^2-(z^3-z)*y‖ ≤ 247/2 := by
    calc
      _ ≤ ‖(AlgebraicData.a3 P : ℂ)-(AlgebraicData.beta P : ℂ)*z^2‖+‖(z^3-z)*y‖ := norm_sub_le _ _
      _ ≤ (‖(AlgebraicData.a3 P : ℂ)‖+‖(AlgebraicData.beta P : ℂ)*z^2‖)+‖(z^3-z)*y‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖(AlgebraicData.a3 P : ℂ)‖+‖(AlgebraicData.beta P : ℂ)‖*‖z^2‖+‖z^3-z‖*‖y‖ := by simp only [norm_mul]
      _ ≤ 3/2+(5/4)*16+68*(3/2) := by gcongr
      _ = _ := by norm_num
  rw [quartic_parameter_difference d e h0]
  calc
    _ ≤ ‖((d.v 1-e.v 1 : ℝ) : ℂ)*((AlgebraicData.a3 P : ℂ)-z*(z-1)*y)+
        ((d.v 2-e.v 2 : ℝ) : ℂ)*((AlgebraicData.a3 P : ℂ)-(AlgebraicData.beta P : ℂ)*z^2-(z^3-z)*y)‖+
        ‖((d.v 3-e.v 3 : ℝ) : ℂ)*z‖ := norm_add_le _ _
    _ ≤ ‖((d.v 1-e.v 1 : ℝ) : ℂ)*((AlgebraicData.a3 P : ℂ)-z*(z-1)*y)‖+
        ‖((d.v 2-e.v 2 : ℝ) : ℂ)*((AlgebraicData.a3 P : ℂ)-(AlgebraicData.beta P : ℂ)*z^2-(z^3-z)*y)‖+
        ‖((d.v 3-e.v 3 : ℝ) : ℂ)*z‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ε*(63/2)+ε*(247/2)+ε*4 := by
      simp only [norm_mul]
      gcongr
      exact hδ' 1 (by decide)
      exact hδ' 2 (by decide)
      exact hδ' 3 (by decide)
    _ ≤ 160*ε := by nlinarith

#print axioms quartic_parameter_difference
#print axioms quartic_parameter_bound
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
