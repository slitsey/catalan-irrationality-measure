module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.ResidueOrders
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Raw

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem projectionFactor_analyticAt (d : Data) {j : ℝ} (hj : j ≠ 0) :
    AnalyticAt ℂ (projectionFactor d j) (j : ℂ) := by
  have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  exact analyticAt_const.mul (analyticAt_const.add
    ((analyticAt_id.mul analyticAt_const).inv (mul_ne_zero hjc hjc)))

theorem projectionFactor_ne_zero (d : Data) (hη : 0 < d.η) {j : ℝ} (hj : j ≠ 0) :
    projectionFactor d j (j : ℂ) ≠ 0 := by
  have he : projectionFactor d j (j : ℂ) = zPrime d.η (j : ℂ) := by
    simp only [projectionFactor,zPrime,mul_inv_rev,pow_two]
  rw [he]
  exact zPrime_real_ne_zero hη

/-- The finite polynomial multiplicity is unchanged by the regular raw lift. -/
theorem polynomial_projection_order (d : Data) (hη : 0 < d.η) {j a : ℝ}
    (hj : j ≠ 0) (hja : d.realProjection j = a) {p R : Polynomial ℝ} {m : ℕ}
    (hp : p = (X-C a)^m*R) (hR : R.eval a ≠ 0) :
    meromorphicOrderAt (fun w => CoverAux.eval p (d.z w)) (j : ℂ) = (m : WithTop ℤ) := by
  let U : ℂ → ℂ := fun w => projectionFactor d j w^m*CoverAux.eval R (d.z w)
  have hRa : AnalyticAt ℂ (fun w => CoverAux.eval R (d.z w)) (j : ℂ) :=
    ((Polynomial.differentiable (R.map (algebraMap ℝ ℂ))).analyticAt (d.z (j : ℂ))).comp
      (projection_analytic_real d hj)
  have hU : AnalyticAt ℂ U (j : ℂ) := ((projectionFactor_analyticAt d hj).pow m).mul hRa
  have hR0 : CoverAux.eval R (d.z (j : ℂ)) ≠ 0 := by
    rw [Data.z_ofReal,hja,eval_real]
    exact Complex.ofReal_ne_zero.mpr hR
  apply meromorphic_order_of_factor hU (mul_ne_zero
    (pow_ne_zero m (projectionFactor_ne_zero d hη hj)) hR0)
  have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  filter_upwards [eventually_ne_nhds hjc] with w hw
  dsimp only [U]
  rw [hp,CoverAux.eval_mul,CoverAux.eval_pow,CoverAux.eval_sub,CoverAux.eval_X,CoverAux.eval_C,
    ← hja,← Data.z_ofReal,projection_difference_factor d hj hw,mul_pow]
  ring

#print axioms polynomial_projection_order

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
