module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.ParameterVariation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex CatalanMeasure.Parametric

noncomputable def parameterLinear {P : Parameters} (d e : AlgebraicData P) (z : ℂ) : ℂ :=
  ((d.v 1-e.v 1 : ℝ) : ℂ)*z*(z-1)+((d.v 2-e.v 2 : ℝ) : ℂ)*(z^3-z)

theorem parameterLinear_bound {P : Parameters} (d e : AlgebraicData P) {z : ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hδ : ∀ i : Fin 4, i ≠ 0 → |d.v i-e.v i| ≤ ε)
    (hz : ‖z‖ ≤ 4) : ‖parameterLinear d e z‖ ≤ 88*ε := by
  have hzm : ‖z-1‖ ≤ 5 := by
    have h := norm_sub_le z (1 : ℂ)
    norm_num at h
    linarith
  have hz3 : ‖z^3‖ ≤ 64 := by rw [norm_pow]; nlinarith [sq_nonneg (‖z‖-4),norm_nonneg z]
  have hzs : ‖z^3-z‖ ≤ 68 := (norm_sub_le _ _).trans (by linarith)
  have hd (i : Fin 4) (hi : i ≠ 0) : ‖((d.v i-e.v i : ℝ) : ℂ)‖ ≤ ε := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hδ i hi
  calc
    _ ≤ ‖((d.v 1-e.v 1 : ℝ) : ℂ)*z*(z-1)‖+
        ‖((d.v 2-e.v 2 : ℝ) : ℂ)*(z^3-z)‖ := norm_add_le _ _
    _ ≤ ε*4*5+ε*68 := by
      simp only [norm_mul]
      gcongr
      exact hd 1 (by decide)
      exact hd 2 (by decide)
    _ = _ := by ring

#print axioms parameterLinear_bound
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
