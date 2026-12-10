module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Global

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology Polynomial CatalanMeasure.Parametric

theorem root_germ_unique {P : Parameters} (d : AlgebraicData P) {z : ℂ} {r s : ℂ → ℂ}
    (hr : ContinuousAt r z) (hs : ContinuousAt s z) (he : r z = s z)
    (hrr : ∀ᶠ t in 𝓝 z, d.G (r t) t = 0) (hsr : ∀ᶠ t in 𝓝 z, d.G (s t) t = 0)
    (hy : d.Gy (r z) z ≠ 0) : r =ᶠ[𝓝 z] s := by
  obtain ⟨g,_,_,_,hu⟩ := quartic_local_root d (hrr.self_of_nhds) hy
  have huR := (tendsto_id.prodMk_nhds hr).eventually hu
  have hsc : Tendsto (fun t => (t,s t)) (𝓝 z) (𝓝 (z,r z)) := by
    rw [he]
    exact tendsto_id.prodMk_nhds hs
  have huS := hsc.eventually hu
  filter_upwards [huR,huS,hrr,hsr] with t htR htS htrootR htrootS
  exact ((htR.mp htrootR).symm).trans (htS.mp htrootS)

theorem analytic_roots_eqOn {P : Parameters} (d : AlgebraicData P) {U : Set ℂ} {r s : ℂ → ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hr : AnalyticOnNhd ℂ r U)
    (hs : AnalyticOnNhd ℂ s U) (hrr : ∀ t ∈ U, d.G (r t) t = 0)
    (hsr : ∀ t ∈ U, d.G (s t) t = 0) {z : ℂ} (hz : z ∈ U)
    (he : r z = s z) (hy : d.Gy (r z) z ≠ 0) : Set.EqOn r s U := by
  have hg := root_germ_unique d (hr z hz).continuousAt (hs z hz).continuousAt he
    (Filter.Eventually.mono (hU.mem_nhds hz) (fun t ht => hrr t ht)) (Filter.Eventually.mono (hU.mem_nhds hz) (fun t ht => hsr t ht)) hy
  exact hr.eqOn_of_preconnected_of_eventuallyEq hs hconn hz hg

theorem exists_regular_branch_matches {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {U V : Set ℂ} [SimplyConnectedSpace U]
    (hU : IsOpen U) (hV : IsOpen V) (hconn : IsPreconnected (U ∩ V))
    (hReg : ∀ z ∈ U, 0 < z.im ∧ z ≠ d.w) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f V) (hroot : ∀ z ∈ V, d.G (f z) z = 0)
    (z₀ : U) (hz₀ : (z₀ : ℂ) ∈ V) :
    ∃ r : ℂ → ℂ, AnalyticOnNhd ℂ r U ∧ (∀ z ∈ U, d.G (r z) z = 0) ∧ Set.EqOn r f (U ∩ V) := by
  obtain ⟨r,hra,hr0,hrr⟩ := exists_regular_branch h hU hReg z₀ (hroot z₀ hz₀)
  refine ⟨r,hra,hrr,?_⟩
  apply analytic_roots_eqOn d (hU.inter hV) hconn (hra.mono Set.inter_subset_left)
    (hf.mono Set.inter_subset_right) (fun z hz => hrr z hz.1) (fun z hz => hroot z hz.2)
    (z := z₀) ⟨z₀.property,hz₀⟩ hr0
  exact upper_simple h (hReg z₀ z₀.property).1 (hReg z₀ z₀.property).2 (hrr z₀ z₀.property)

#print axioms exists_regular_branch_matches
#print axioms root_germ_unique
#print axioms analytic_roots_eqOn

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets


