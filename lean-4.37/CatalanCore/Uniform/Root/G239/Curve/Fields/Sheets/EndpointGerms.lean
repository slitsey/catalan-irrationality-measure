module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryLimit
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryRealAnalytic
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryEndLimit
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RealGerms

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem simple_upper_limit_real_near {P : Parameters} (d : AlgebraicData P)
    {r : ℂ → ℂ} {a : ℝ} {L : ℂ}
    (hlim : Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 L))
    (hG : d.G L a=0) (hGy : d.Gy L a ≠ 0) (hL : L.im=0)
    (hroot : ∀ z, 0 < z.im → d.G (r z) z=0) :
    ∀ᶠ t : ℝ in 𝓝 a, (boundaryValue r t).im=0 := by
  obtain ⟨F,hF,he⟩ := simple_upper_limit_germ d hlim hG hGy hroot
  have hvalue : F a=L := by
    have hv := boundaryValue_eq hF he
    haveI := upper_real_nhds_neBot a
    have hlimF := boundaryValue_tendsto (show HasUpperGerm r a from ⟨F,hF,he⟩)
    rw [hv] at hlimF
    exact tendsto_nhds_unique hlimF hlim
  have hreal := Marked.real_root_germ_real d hF.continuousAt
    (boundary_germ_quartic d hF he hroot) (hvalue.symm ▸ hGy) (hvalue.symm ▸ hL)
  filter_upwards [hreal,boundaryValue_real_germ hF he] with t ht htF
  rw [htF]
  exact ht

theorem boundary_pair_propagates_with_germs {r s : ℂ → ℂ} {S : Set ℝ}
    (hr : ∀ x ∈ S, HasUpperGerm r x) (hs : ∀ x ∈ S, HasUpperGerm s x)
    (hS : IsPreconnected S) {x : ℝ} (hx : x ∈ S)
    (he : ∀ᶠ t : ℝ in 𝓝 x, star (boundaryValue r t)=boundaryValue s t) :
    ∀ t ∈ S, star (boundaryValue r t)=boundaryValue s t := by
  have har : AnalyticOnNhd ℝ (boundaryValue r) S := by
    intro t ht
    obtain ⟨F,hF,he⟩ := hr t ht
    exact boundaryValue_real_analytic hF he
  have has : AnalyticOnNhd ℝ (boundaryValue s) S := by
    intro t ht
    obtain ⟨F,hF,he⟩ := hs t ht
    exact boundaryValue_real_analytic hF he
  have hstar : AnalyticOnNhd ℝ (fun t => star (boundaryValue r t)) S := by
    intro t ht
    simpa only [Function.comp_def,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,← Complex.star_def] using
      (Complex.conjCLE.toContinuousLinearMap.analyticAt (boundaryValue r t)).comp
        (f := boundaryValue r) (har t ht)
  exact hstar.eqOn_of_preconnected_of_eventuallyEq has hS hx he

#print axioms simple_upper_limit_real_near
#print axioms boundary_pair_propagates_with_germs

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
