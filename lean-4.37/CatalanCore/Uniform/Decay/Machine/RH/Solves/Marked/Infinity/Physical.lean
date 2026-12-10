module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.RawMatrix
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Phase

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Matrix Filter Topology Set Metric Bornology CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

noncomputable def physicalDiagonal {P : Parameters} (C : Curve P) (j : ℕ) (v : ℤ)
    (z : ℂ) (a : Fin 4) : ℂ :=
  exponential C j a z * (![1, freePhase C j, 1, 1] : Fin 4 → ℂ) a *
    (![z ^ v, z, 1, z ^ (-v)] : Fin 4 → ℂ) a

theorem physicalDiagonal_ne_zero {P : Parameters} (C : Curve P) (j : ℕ) (v : ℤ)
    {z : ℂ} (hz : z ≠ 0) (a : Fin 4) : physicalDiagonal C j v z a ≠ 0 := by
  fin_cases a <;> simp [physicalDiagonal, exponential, freePhase, Complex.exp_ne_zero,
    zpow_ne_zero _ hz, hz]

theorem physicalDiagonal_analytic {P : Parameters} (C : Curve P) (j : ℕ) (v : ℤ)
    {R : ℝ} (hR : 0 ≤ R) (hL : -C.uL ≤ R) (hM : C.m₂ ≤ R)
    {z : ℂ} (hz : z ∈ exterior R) (a : Fin 4) :
    AnalyticAt ℂ (fun w => physicalDiagonal C j v w a) z := by
  have hz0 := exterior_nonzero hR hz
  have hE := exponential_analytic C j a hL hM hz
  fin_cases a
  · exact (hE.mul analyticAt_const).mul (analyticAt_id.zpow hz0)
  · exact (hE.mul analyticAt_const).mul analyticAt_id
  · exact (hE.mul analyticAt_const).mul analyticAt_const
  · exact (hE.mul analyticAt_const).mul (analyticAt_id.zpow hz0)

theorem physicalFrame_factor {P : Parameters} (C : Curve P) (j : ℕ) (v : ℤ)
    (z s t : ℂ) :
    rawFrame (physicalDiagonal C j v z) s t =
      modelShear v z (s / exponential C j 2 z) (t / exponential C j 2 z) * outer C j z := by
  ext i a
  fin_cases i <;> fin_cases a <;>
    simp [rawFrame, physicalDiagonal, modelShear, model, outer, exponential,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.diagonal_apply,
      Complex.exp_ne_zero]
    <;> ring

#print axioms physicalDiagonal_analytic
#print axioms physicalFrame_factor

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
