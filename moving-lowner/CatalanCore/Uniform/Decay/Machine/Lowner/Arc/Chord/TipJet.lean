module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Cubic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology

 theorem projected_tip_jet {v : ℂ → ℂ} (hv : AnalyticAt ℂ v 0) (hv0 : v 0=I) (ξ η : ℝ) :
    let γ : ℂ → ℂ := fun ζ => CoverAux.projection ξ η (v ζ)
    AnalyticAt ℂ γ 0 ∧ deriv γ 0=0 ∧
      HasDerivAt (deriv γ) (-(η:ℂ)*I*(deriv v 0)^2) 0 := by
  let γ : ℂ → ℂ := fun ζ => CoverAux.projection ξ η (v ζ)
  have hpa : AnalyticAt ℂ (CoverAux.projection ξ η) (v 0) := by
    rw [hv0]
    unfold CoverAux.projection
    exact analyticAt_const.fun_add (analyticAt_const.fun_mul
      (analyticAt_id.fun_sub (analyticAt_id.inv I_ne_zero)))
  have hγ : AnalyticAt ℂ γ 0 := by
    simpa only [Function.comp_def] using AnalyticAt.comp (f := v) hpa hv
  have hgerm : deriv γ =ᶠ[𝓝 (0:ℂ)]
      (fun ζ => CoverAux.zPrime η (v ζ)*deriv v ζ) := by
    have hu : ∀ᶠ ζ in 𝓝 (0:ℂ), v ζ ∈ CoverAux.upper :=
      hv.continuousAt.preimage_mem_nhds (CoverAux.upper_open.mem_nhds (by rw [hv0]; exact CoverAux.I_mem_upper))
    filter_upwards [hv.eventually_analyticAt,hu] with ζ hζ huζ
    exact ((CoverAux.hasDerivAt_projection ξ η huζ).comp ζ hζ.differentiableAt.hasDerivAt).deriv
  have hfirst : deriv γ 0=0 := by
    rw [hgerm.eq_of_nhds,hv0,CoverAux.zPrime_I,zero_mul]
  have hz : HasDerivAt (fun ζ => CoverAux.zPrime η (v ζ))
      (-(η:ℂ)*I*deriv v 0) 0 := by
    have hh : HasDerivAt (CoverAux.zPrime η) (-(η:ℂ)*I) (v 0) := by
      rw [hv0]
      exact CoverAux.hasDerivAt_zPrime_I η
    exact hh.comp 0 hv.differentiableAt.hasDerivAt
  have hprod := hz.fun_mul hv.deriv.differentiableAt.hasDerivAt
  have hsecond : HasDerivAt (deriv γ) (-(η:ℂ)*I*(deriv v 0)^2) 0 := by
    have hh : HasDerivAt (fun ζ => CoverAux.zPrime η (v ζ)*deriv v ζ)
        (-(η:ℂ)*I*(deriv v 0)^2) 0 := by
      convert hprod using 1
      rw [hv0,CoverAux.zPrime_I]
      ring
    exact hh.congr_of_eventuallyEq hgerm
  exact ⟨hγ,hfirst,hsecond⟩

#print axioms projected_tip_jet
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

