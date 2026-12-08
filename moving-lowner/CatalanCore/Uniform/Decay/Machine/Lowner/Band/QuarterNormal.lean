module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterDerivative
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterPrimitive

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem quarter_projection_derivative (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0)
    {u : ℂ} (hu : u ∈ quarter) (hL : DifferentiableAt ℂ (quarterLift d j) u) :
    zPrime d.η (quarterLift d j u)*deriv (quarterLift d j) u = 2*u := by
  have hh := (hasDerivAt_projection d.ξ d.η (quarterLift_mem_upper d h hj hu)).comp u hL.hasDerivAt
  have heq : (projection d.ξ d.η ∘ quarterLift d j) = (fun u : ℂ => d.z j+u^2) := by
    funext v
    exact quarterLift_projection d h hj v
  rw [heq] at hh
  have hg := ((hasDerivAt_id u).pow 2).const_add (d.z j)
  have hd := hh.unique hg
  simpa only [id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one] using hd

/-- At a simple radical endpoint with zero marked phase, the potential in the
square-root coordinate has a zero of order exactly three. -/
theorem simple_phase_potential_extension (d : Data) (h : d.Admissible) {Θ W : ℂ → ℂ} {v : ℂ}
    (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hH : CoverAux.eval d.H (d.realProjection j : ℂ) ≠ 0)
    (hc : d.roots.count (d.realProjection j) = 1)
    (hv : Tendsto Θ (𝓝[upper] (j : ℂ)) (𝓝 v)) :
    ∃ K V : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ K 0 = v ∧ deriv K 0 ≠ 0 ∧
      K =ᶠ[𝓝[quarter] (0 : ℂ)] (fun u => Θ (quarterLift d j u)) ∧
      AnalyticAt ℂ V 0 ∧ V =ᶠ[𝓝[quarter] (0 : ℂ)] (fun u => W (quarterLift d j u)) ∧
      deriv V =ᶠ[𝓝 (0 : ℂ)] (fun u => 2*u*K u) := by
  obtain ⟨K,hK,hK0,hKe,hKexp⟩ := quarter_phase_extension d h hexp hj hp h1 he hv
  have hKd := quarter_phase_derivative_nonzero hK hKexp
    (quarterExp_derivative_nonzero d h hj hp h1 he hH hc)
  have hLa := (quarterLift_analytic d h j).eventually_analyticAt
  have hdW : ∀ᶠ u in 𝓝[quarter] (0 : ℂ),
      HasDerivAt (fun v => W (quarterLift d j v)) (2*u*K u) u := by
    filter_upwards [hLa.filter_mono nhdsWithin_le_nhds,hKe,self_mem_nhdsWithin] with u hlu hku hu
    have hwu := quarterLift_mem_upper d h hj hu
    have hw := hW.differentiableAt (upper_open.mem_nhds hwu)
    have hh := hw.hasDerivAt.comp u hlu.differentiableAt.hasDerivAt
    have hpj := quarter_projection_derivative d h hj hu hlu.differentiableAt
    have heder : deriv W (quarterLift d j u)*deriv (quarterLift d j) u = 2*u*K u := by
      rw [hder _ hwu,mul_assoc,hpj,hku]
      ring
    simpa only [Function.comp_def,heder] using hh
  have hF : AnalyticAt ℂ (fun u : ℂ => 2*u*K u) 0 :=
    (analyticAt_const.mul analyticAt_id).mul hK
  obtain ⟨V,hV,hVe,hVd⟩ := extend_primitive_quarter
    (hdW.mono fun u hu => hu.differentiableAt) hF (hdW.mono fun u hu => hu.deriv)
  exact ⟨K,V,hK,hK0,hKd,hKe,hV,hVe,hVd⟩

theorem zero_phase_cubic_normal_form (d : Data) (h : d.Admissible) {Θ W : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hH : CoverAux.eval d.H (d.realProjection j : ℂ) ≠ 0)
    (hc : d.roots.count (d.realProjection j) = 1)
    (hzero : Tendsto Θ (𝓝[upper] (j : ℂ)) (𝓝 0)) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧
      V =ᶠ[𝓝[quarter] (0 : ℂ)] (fun u => W (quarterLift d j u)) ∧
      analyticOrderAt (fun u => V u-V 0) 0 = 3 := by
  obtain ⟨K,V,hK,hK0,hKd,hKe,hV,hVe,hVd⟩ :=
    simple_phase_potential_extension d h hW hexp hder hj hp h1 he hH hc hzero
  exact ⟨V,hV,hVe,cubic_order_of_phase hV hK hK0 hKd hVd⟩

#print axioms zero_phase_cubic_normal_form

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
