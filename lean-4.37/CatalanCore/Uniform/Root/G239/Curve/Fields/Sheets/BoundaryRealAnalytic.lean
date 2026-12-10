module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryRoots

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundaryValue_real_germ {r F : ℂ → ℂ} {x : ℝ} (hF : AnalyticAt ℂ F (x : ℂ))
    (he : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → r z = F z) :
    ∀ᶠ u : ℝ in 𝓝 x, boundaryValue r u = F u := by
  have ht : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝 x) (𝓝 (x : ℂ)) := Complex.continuous_ofReal.tendsto x
  filter_upwards [ht.eventually (upperExtension_germ hF he)] with u hu
  have hh := hu (by simp only [Complex.ofReal_im, le_refl])
  simpa only [upperExtension,Complex.ofReal_im,lt_self_iff_false,ite_false,Complex.ofReal_re] using hh

theorem boundaryValue_real_analytic {r F : ℂ → ℂ} {x : ℝ} (hF : AnalyticAt ℂ F (x : ℂ))
    (he : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → r z = F z) : AnalyticAt ℝ (boundaryValue r) x := by
  have hFR : AnalyticAt ℝ F (x : ℂ) := hF.restrictScalars
  have hc : AnalyticAt ℝ (fun u : ℝ => F (u : ℂ)) x :=
    hFR.comp (f := fun u : ℝ => (u : ℂ)) (Complex.ofRealCLM.analyticAt x)
  exact hc.congr (Filter.EventuallyEq.symm (boundaryValue_real_germ hF he))

theorem boundary_analytic_on_interval_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hra : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (y k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z)) (I : Fin 9) (k : Fin 4) :
    AnalyticOnNhd ℝ (boundaryValue (y k)) (e.interval I ∩ {x : ℝ | x ≠ 0}) := by
  intro x hx
  obtain ⟨F,hF,he⟩ := exists_upper_boundary_germ h I hx.1 hx.2 (y k) (hra k) (hrq k)
  exact boundaryValue_real_analytic hF he

theorem boundary_analytic_on_interval {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y) (I : Fin 9) (k : Fin 4) :
    AnalyticOnNhd ℝ (boundaryValue (y k)) (e.interval I ∩ {x : ℝ | x ≠ 0}) :=
  boundary_analytic_on_interval_core h hy.analytic hy.quartic hy.injective I k

theorem boundary_conjugation_propagates_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hra : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (y k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z)) (I : Fin 9)
    {S : Set ℝ} (hS : IsPreconnected S) (hsub : S ⊆ e.interval I ∩ {x : ℝ | x ≠ 0})
    (i j : Fin 4) {x : ℝ} (hx : x ∈ S)
    (he : ∀ᶠ u : ℝ in 𝓝 x, star (boundaryValue (y i) u) = boundaryValue (y j) u) :
    ∀ u ∈ S, star (boundaryValue (y i) u) = boundaryValue (y j) u := by
  have hi := (boundary_analytic_on_interval_core h hra hrq hri I i).mono hsub
  have hj := (boundary_analytic_on_interval_core h hra hrq hri I j).mono hsub
  have hstar : AnalyticOnNhd ℝ (fun u => star (boundaryValue (y i) u)) S := by
    intro u hu
    simpa only [Function.comp_def,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,← Complex.star_def] using
      (Complex.conjCLE.toContinuousLinearMap.analyticAt (boundaryValue (y i) u)).comp (f := boundaryValue (y i)) (hi u hu)
  exact hstar.eqOn_of_preconnected_of_eventuallyEq hj hS hx he

theorem boundary_conjugation_propagates {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y) (I : Fin 9)
    {S : Set ℝ} (hS : IsPreconnected S) (hsub : S ⊆ e.interval I ∩ {x : ℝ | x ≠ 0})
    (i j : Fin 4) {x : ℝ} (hx : x ∈ S)
    (he : ∀ᶠ u : ℝ in 𝓝 x, star (boundaryValue (y i) u) = boundaryValue (y j) u) :
    ∀ u ∈ S, star (boundaryValue (y i) u) = boundaryValue (y j) u :=
  boundary_conjugation_propagates_core h hy.analytic hy.quartic hy.injective I hS hsub i j hx he

#print axioms boundaryValue_real_analytic
#print axioms boundary_conjugation_propagates

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets


