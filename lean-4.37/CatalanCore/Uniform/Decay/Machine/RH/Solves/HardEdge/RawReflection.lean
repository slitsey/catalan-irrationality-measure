module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.GaugeReal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootOrientation
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootFrame
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RootReflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ReflectionMatrices

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
open ContourProof

theorem rootCoefficient_reflected {z : ℂ} (him : z.im ≠ 0) :
    rootCoefficient (star z) = -star (rootCoefficient z) := by
  have hs : 1 - z ∈ Complex.slitPlane := Or.inr (by simpa using neg_ne_zero.mpr him)
  have hh : (1 - star z) ^ (1 / 2 : ℂ) = star ((1 - z) ^ (1 / 2 : ℂ)) := by
    simpa only [Complex.star_def, map_sub, map_one, map_div₀, map_ofNat] using
      Complex.conj_cpow (1 - z) (1 / 2 : ℂ) (Complex.slitPlane_arg_ne_pi hs)
  change Complex.I * (1 - star z) ^ (1 / 2 : ℂ) = -star (Complex.I * (1 - z) ^ (1 / 2 : ℂ))
  rw [hh, star_mul']
  simp

theorem rowCoefficient_reflected (p : Beta.Tuple) {H : ℂ → ℂ} {z : ℂ}
    (him : z.im ≠ 0) (hH : H (star z) = star (H z)) :
    rowCoefficient p H rootCoefficient (star z) = star (rowCoefficient p H rootCoefficient z) := by
  simp only [rowCoefficient, rootCoefficient_reflected him, hH,
    star_div₀, star_mul', star_zpow₀, star_sub, star_one]
  simp

theorem rootCore_reflected (p : Beta.Tuple) (m : ℝ) (w d q s : ℂ) :
    rootCore p m (star w) (star d) (star q) (star s) = entryConjugate (rootCore p m w d q s) := by
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [rootCore, entryConjugate, Complex.star_def, ← Complex.exp_conj, ← Complex.cosh_conj,
      ← Complex.sinh_conj, map_mul, map_div₀, map_zpow₀, map_inv₀, map_neg, map_ofNat, Complex.conj_ofReal]

/-- The normalized true frame reflects entrywise on the symmetric local domain. -/
theorem CurveData.actual_frame_reflection {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} (X : CurveData C D) :
    ∀ᶠ z in 𝓝 (-1 : ℂ), z ∈ X.domain → z.im ≠ 0 → ∀ j : ℕ, 1 ≤ j → ∀ t k o,
      X.actualFrame j t k o (star z) = entryConjugate (X.actualFrame j t k o z) := by
  filter_upwards [X.gauge_reflection] with z hE hz him j hj t k o
  have hH := X.coefficient_reflection z (X.domain_subset hz)
  have hw := phaseRoot_ne_zero (X.coefficient_ne z (X.domain_subset hz)) him
  have hws := phaseRoot_ne_zero (X.coefficient_ne (star z) (X.domain_subset (X.domain_reflected hz))) (by simpa [Complex.star_def] using neg_ne_zero.mpr him)
  have hm := size_ne_zero hP hj
  have hEg : X.gauge (P.n0*j : ℝ) (leftConstant C j) (star z) =
      entryConjugate (X.gauge (P.n0*j : ℝ) (leftConstant C j) z) := by
    ext r a
    exact hE j r a
  dsimp only [actualFrame, CurveData.frame, physicalFrame]
  rw [rawFrame_eq_rootFrame, rawFrame_eq_rootFrame, rootFrame_eq_core _ _ _ _ _ hm hws,
    rootFrame_eq_core _ _ _ _ _ hm hw, phaseRoot_reflected him hH, rowCoefficient_reflected _ him hH,
    z₂_star_nonreal him, sq_star_nonreal him, hEg, rootCore_reflected, entryConjugate_mul]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

