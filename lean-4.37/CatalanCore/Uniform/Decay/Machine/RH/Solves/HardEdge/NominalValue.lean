module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.NominalCurve
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.GaugeCenters
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CenterPhases

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology CatalanMeasure.Parametric

theorem nominalFactor_power (P : Parameters) (j : ℕ) (z : ℂ) :
    (1 - 1 / z) ^ (Beta.nominal P j).h * z ^ (-(Beta.nominal P j).C) = nominalFactor P z ^ j := by
  have hh : (Beta.nominal P j).h = (Beta.nominal P 1).h * (j : ℤ) := by
    simp [Beta.nominal, Parameters.h]
  have hc : (Beta.nominal P j).C = (Beta.nominal P 1).C * (j : ℤ) := by
    simp [Beta.nominal, Parameters.C, Parameters.L, Parameters.n, Parameters.b, Parameters.q, Parameters.g]
    ring
  simp only [hh, hc, ← neg_mul, zpow_mul, zpow_natCast, mul_pow, nominalFactor]

theorem center_exponential {P : Parameters} (C : Curve P) (j : ℕ) :
    Complex.exp ((P.n0*j : ℝ) * (C.g 0 (-1) - C.g 2 (-1))) =
      Complex.exp ((P.n0*j : ℝ) * (star (C.g 0 (-1)) - C.g 2 (-1))) * gapPhase C j ^ 2 := by
  have hd : C.g 0 (-1) - star (C.g 0 (-1)) =
      -(2 * ((C.g 2 ((1+C.m₁)/2)).im : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp [Complex.star_def, Complex.mul_re, Complex.mul_im, phase_zero_im_center C] <;> ring
  rw [gapPhase, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination ((P.n0 : ℂ) * (j : ℂ)) * hd

/-- The constant nominal factor is fixed by the shared left-band normalization and the gap character. -/
theorem CurveData.nominal_center_value {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} (X : CurveData C D) (j : ℕ) (o : Offset P) :
    nominalFactor P (-1) ^ j * Complex.exp ((P.n0*j : ℝ) * X.A (-1)) =
      sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ * (-1 : ℂ) ^ (Beta.nominal P j).g * gapPhase C j ^ 2 := by
  have hh := nominal_row_center hP C j o
  have hq : Beta.z₂ (-1) = (-1 : ℂ) := by norm_num [Beta.z₂, Beta.sq]
  rw [Seams.rowProduct, hq] at hh
  rw [← nominalFactor_power P j (-1), X.gauge_centers.1, center_exponential C j]
  have hp := zpow_ne_zero (Beta.nominal P j).g (by norm_num : (-1 : ℂ) ≠ 0)
  simp only [zpow_neg] at hh ⊢
  linear_combination (norm := (field_simp; ring)) ((-1 : ℂ) ^ (Beta.nominal P j).g * gapPhase C j ^ 2) * hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
