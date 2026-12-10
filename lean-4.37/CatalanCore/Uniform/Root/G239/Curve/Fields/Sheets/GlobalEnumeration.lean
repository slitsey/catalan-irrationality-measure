module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.GlobalNode
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.NodeLocalEnumeration

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem exists_upper_node_enumeration {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) :
    ∃ r : Fin 4 → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im}) ∧
      r 0 d.w = d.yw ∧ r 3 d.w = d.yw ∧
      (∀ i z, 0 < z.im → d.G (r i z) z = 0) ∧
      ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z) := by
  obtain ⟨f,hfa,hf0,hf3,hfr,hfinj⟩ := complex_node_local_enumeration h
  have hroot (i : Fin 4) : ∀ᶠ z in 𝓝 d.w, d.G (f i z) z = 0 :=
    hfr.mono (fun z hz => hz i)
  choose r hra hrr hrf using fun i => global_branch_from_node_germ h (f i) (hfa i) (hroot i)
  have hr0 : r 0 d.w = d.yw := (hrf 0).self_of_nhds.trans hf0
  have hr3 : r 3 d.w = d.yw := (hrf 3).self_of_nhds.trans hf3
  refine ⟨r,hra,hr0,hr3,hrr,?_⟩
  have he : ∀ᶠ z in 𝓝 d.w, ∀ i, r i z = f i z := eventually_all.mpr hrf
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hbase : ∀ᶠ z in 𝓝[≠] d.w, Function.Injective (fun i => r i z) ∧ 0 < z.im := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,hfinj,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (hU.mem_nhds h.w_im)] with z hz hi hzU
    refine ⟨?_,hzU⟩
    simpa only [hz] using hi
  obtain ⟨z₀,hz₀inj,hz₀im⟩ := hbase.exists
  intro z hz hw i j hij
  have hsame : EqOn (r i) (r j) {z : ℂ | 0 < z.im} :=
    analytic_roots_eqOn d hU (convex_halfSpace_im_gt 0).isPreconnected (hra i) (hra j)
      (hrr i) (hrr j) hz hij (upper_simple h hz hw (hrr i z hz))
  exact hz₀inj (hsame hz₀im)

#print axioms exists_upper_node_enumeration

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
