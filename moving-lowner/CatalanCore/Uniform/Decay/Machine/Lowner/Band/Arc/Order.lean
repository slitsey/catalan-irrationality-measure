module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterNormal
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux

/-- A nonzero endpoint phase gives order two in the quarter coordinate. -/
 theorem quadratic_order_of_phase {V K : ℂ → ℂ} (hV : AnalyticAt ℂ V 0)
    (hK : AnalyticAt ℂ K 0) (hK0 : K 0 ≠ 0)
    (hd : deriv V =ᶠ[𝓝 (0:ℂ)] (fun u => 2*u*K u)) :
    analyticOrderAt (fun u => V u-V 0) 0=2 := by
  have hKo : analyticOrderAt K 0=0 := hK.analyticOrderAt_eq_zero.mpr hK0
  have hlin : AnalyticAt ℂ (fun u : ℂ => 2*u) 0 := analyticAt_const.fun_mul analyticAt_id
  have hlo : analyticOrderAt (fun u : ℂ => 2*u) 0=1 := by
    apply hlin.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    · simp
    · have hh := ((hasDerivAt_id (0:ℂ)).const_mul 2).deriv
      simp only [id_eq,mul_one] at hh
      rw [hh]
      norm_num
  have hdo : analyticOrderAt (deriv V) 0=1 := by
    rw [analyticOrderAt_congr hd,analyticOrderAt_fun_mul hlin hK,hlo,hKo]
    norm_num
  have hh := hV.analyticOrderAt_deriv_add_one
  rw [hdo] at hh
  convert hh.symm using 1 <;> norm_num

#print axioms quadratic_order_of_phase
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
