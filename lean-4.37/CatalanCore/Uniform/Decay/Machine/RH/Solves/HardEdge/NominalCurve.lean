module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CurveData
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.NominalConstant
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.WeightNominal

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set CatalanMeasure.Parametric

noncomputable def nominalFactor (P : Parameters) (z : ℂ) : ℂ :=
  (1 - 1 / z) ^ (Beta.nominal P 1).h * z ^ (-(Beta.nominal P 1).C)

theorem regularCorrection_scaled {P : Parameters} (hP : Admissible P) (z : ℂ) :
    (P.n0 : ℂ) * regularCorrection P z =
      -((Beta.nominal P 1).h : ℂ) / (z - 1) +
        (((Beta.nominal P 1).h + (Beta.nominal P 1).C : ℤ) : ℂ) / z := by
  have hn : (P.n0 : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hP.1)
  dsimp [regularCorrection, Beta.nominal, Parameters.h, Parameters.C, Parameters.L,
    Parameters.n, Parameters.b, Parameters.q, Parameters.g]
  push_cast
  field_simp
  ring

/-- The analytic correction exactly cancels the nominal factor on one fixed neighborhood. -/
theorem CurveData.nominal_factor_constant {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} (X : CurveData C D) :
    ∀ᶠ z in 𝓝 (-1 : ℂ), nominalFactor P z * Complex.exp ((P.n0 : ℂ) * X.A z) =
      nominalFactor P (-1) * Complex.exp ((P.n0 : ℂ) * X.A (-1)) := by
  apply constant_germ_of_hasDerivAt_zero
  filter_upwards [X.open_set.mem_nhds X.center,
    continuousAt_id.eventually_ne (by norm_num : (-1 : ℂ) ≠ 0),
    continuousAt_id.eventually_ne (by norm_num : (-1 : ℂ) ≠ 1)] with z hz hz0 hz1
  have hA := (X.regular_derivative z hz).const_mul (P.n0 : ℂ)
  rw [regularCorrection_scaled hP z] at hA
  exact nominal_factor_hasDerivAt_zero (Beta.nominal P 1).h (Beta.nominal P 1).C hz0 hz1 hA

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
