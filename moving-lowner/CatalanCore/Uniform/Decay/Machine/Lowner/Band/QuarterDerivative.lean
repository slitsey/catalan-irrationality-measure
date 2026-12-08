module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterOrder
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterPhase

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem square_coordinate_derivative {f : ℂ → ℂ} {J : ℂ} (hf : AnalyticAt ℂ f J) :
    HasDerivAt (fun u : ℂ => f (J+u^2)) 0 0 := by
  have hg : HasDerivAt (fun u : ℂ => J+u^2) 0 0 := by
    convert ((hasDerivAt_id (0 : ℂ)).pow 2).const_add J using 1 <;> norm_num
  have hf' : HasDerivAt f (deriv f J) (J+(0 : ℂ)^2) := by simpa using hf.differentiableAt.hasDerivAt
  have hh := hf'.comp (0 : ℂ) hg
  simpa only [Function.comp_def,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero,mul_zero] using hh

theorem quarterExp_derivative_nonzero (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0)
    (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hH : CoverAux.eval d.H (d.realProjection j : ℂ) ≠ 0)
    (hc : d.roots.count (d.realProjection j) = 1) : deriv (quarterExp d j) 0 ≠ 0 := by
  have hN : AnalyticAt ℂ (fun z => CoverAux.eval d.N z) (d.realProjection j : ℂ) :=
    (Polynomial.differentiable (d.N.map (algebraMap ℝ ℂ))).analyticAt _
  have hn := square_coordinate_derivative hN
  have hπ := square_coordinate_derivative (d.piExtension_analyticAt (d.realProjection j) h1 he)
  have hy := (quarterY_analytic d h hj).differentiableAt.hasDerivAt
  have hp0 : quarterPi d j 0 ≠ 0 := by
    simpa only [quarterPi,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] using
      d.piExtension_ne_zero (d.realProjection j) hp h1 he
  have hd := ((hn.add hy).div hπ hp0).deriv
  have hde : deriv (quarterExp d j) 0 = deriv (quarterY d j) 0 / quarterPi d j 0 := by
    change deriv (quarterExp d j) 0 =
      ((0+deriv (quarterY d j) 0)*quarterPi d j 0 -
        (CoverAux.eval d.N ((d.realProjection j : ℂ)+0^2)+quarterY d j 0)*0)/(quarterPi d j 0)^2 at hd
    rw [hd]
    field_simp
    <;> ring
  rw [hde]
  exact div_ne_zero (quarterY_simple d h hj hH hc).2 hp0

theorem quarter_phase_derivative_nonzero {K G : ℂ → ℂ} (hK : AnalyticAt ℂ K 0)
    (he : (fun u => Complex.exp (K u)) =ᶠ[𝓝 (0 : ℂ)] G)
    (hd : deriv G 0 ≠ 0) : deriv K 0 ≠ 0 := by
  intro hk
  have hh := ((hK.differentiableAt.hasDerivAt.cexp).congr_of_eventuallyEq he.symm).deriv
  rw [hk,mul_zero] at hh
  exact hd hh

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
