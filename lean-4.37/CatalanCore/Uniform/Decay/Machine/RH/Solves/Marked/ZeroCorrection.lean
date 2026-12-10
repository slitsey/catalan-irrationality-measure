module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroPrincipal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Entries

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem zero_raw_additive (f : ℝ → ℂ) (z : ℂ) :
    zeroRaw f z = zeroModel 1 z + Matrix.single 2 3 (primitive f z) := by
  unfold zeroRaw zeroModel
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [triangular, zeroLower, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply]

theorem zero_normalized_correction {P : Parameters} (C : Curve P) (G : Fin 4 → ℂ → ℂ)
    (j : ℕ) (z : ℂ) (f : ℝ → ℂ)
    (hp : zeroGauge C G j z * zeroModel 1 z = zeroModel (gapPhase C j) z * outer C j z) :
    zeroGauge C G j z * zeroRaw f z * (outer C j z)⁻¹ =
      zeroModel (gapPhase C j) z + Matrix.single 2 3
        (primitive f z * Complex.exp (((P.n0 * j : ℝ) : ℂ) * (G 2 z - G 3 z))) := by
  have h3 := congrArg (fun A : Mat => A 3 3) hp
  have h33 : Complex.exp (((P.n0 * j : ℝ) : ℂ) * G 3 z) =
      Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C 3 z) := by
    by_cases him : 0 ≤ z.im <;>
      simpa [zeroGauge, zeroModel, zeroLower, outer, Matrix.mul_apply, Fin.sum_univ_succ, him, Matrix.one_apply] using h3
  have he (a : Fin 4) : Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C a z) *
      (![1, freePhase C j, 1, 1] : Fin 4 → ℂ) a ≠ 0 := by
    fin_cases a <;> simp [freePhase, Complex.exp_ne_zero]
  rw [zero_raw_additive, Matrix.mul_add, Matrix.add_mul, hp, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (outer_unit C j z)), Matrix.mul_one]
  congr 1
  unfold zeroGauge outer
  rw [Seams.sandwich_single _ _ he]
  congr 1
  change Complex.exp (((P.n0 * j : ℝ) : ℂ) * G 2 z) * 1 * primitive f z *
    (Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C 3 z) * 1)⁻¹ = _
  simp only [mul_one]
  rw [← h33, mul_sub, Complex.exp_sub]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
