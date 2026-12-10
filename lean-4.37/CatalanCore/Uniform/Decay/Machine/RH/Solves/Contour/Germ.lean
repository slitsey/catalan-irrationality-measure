module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Primitive
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CurvePhase
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

/-- Every primitive has an ordinary analytic upper-side germ, with its exact boundary value. -/
theorem primitive_germ {P : Parameters} (C : Curve P) {I : Fin 9} {x : ℝ}
    (hx : x ∈ C.interval I) (hm : x ≠ -1) (h0 : x ≠ 0) (h1 : x ≠ 1) (a : Fin 4) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G x ∧ G x = C.g a x ∧
      ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → G z = C.g a z := by
  obtain ⟨Y,hY,heY⟩ := (C.y_real I x hx h0 a).1
  obtain ⟨q,hq,hqx,hq0,heq⟩ := SimpleEnd.analytic_sq_germ hm h1
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast h0
  have hx1 : (x : ℂ) ≠ 1 := by exact_mod_cast h1
  let v : ℂ → ℂ := fun z => Y z + SimpleEnd.correction P q a z
  have hv : AnalyticAt ℂ v x := hY.add (SimpleEnd.correction_analytic hq hq0 hx0 hx1 a)
  have hd : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → HasDerivAt (C.g a) (v z) z := by
    filter_upwards [heY,heq] with z hzY hzq hz
    have hh : HasDerivAt (C.g a) (C.y a z + SimpleEnd.correction P Beta.sq a z) z := C.g_deriv a z hz
    have he : v z = C.y a z + SimpleEnd.correction P Beta.sq a z := by
      dsimp [v,SimpleEnd.correction]
      rw [← hzY hz.le,hzq hz.le]
    rwa [← he] at hh
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (hv.eventually_analyticAt.and hd)
  obtain ⟨G,hG,heG⟩ := StepsProof.primitive_extend_upper
    (fun z hz => (hball hz).1.differentiableAt.differentiableWithinAt)
    (fun z hz => (hball hz).2)
    ((C.g_cont a).mono inter_subset_right)
  refine ⟨G,hG.analyticAt (ball_mem_nhds (x : ℂ) hr),heG ⟨mem_ball_self hr,by simp⟩,?_⟩
  filter_upwards [ball_mem_nhds (x : ℂ) hr] with z hz hzim
  exact heG ⟨hz,hzim⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
