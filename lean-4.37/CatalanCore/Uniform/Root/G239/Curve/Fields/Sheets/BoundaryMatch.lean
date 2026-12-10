module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.GlobalEnumeration

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem upper_branch_matches_local {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {V : Set ℂ} (hV : IsOpen V)
    (hconn : IsPreconnected (V ∩ {z : ℂ | 0 < z.im}))
    (r : ℂ → ℂ) (hr : AnalyticOnNhd ℂ r {z | 0 < z.im})
    (hrr : ∀ z, 0 < z.im → d.G (r z) z = 0)
    (f : Fin 4 → ℂ → ℂ) (hf : ∀ i, AnalyticOnNhd ℂ (f i) V)
    (hfr : ∀ i z, z ∈ V → d.G (f i z) z = 0)
    (hex : ∀ z ∈ V, 0 < z.im → ∀ y : ℂ, d.G y z = 0 → ∃ i, f i z = y)
    {z₀ : ℂ} (hz₀ : z₀ ∈ V) (hz₀im : 0 < z₀.im) (hz₀w : z₀ ≠ d.w) :
    ∃ i : Fin 4, EqOn r (f i) (V ∩ {z : ℂ | 0 < z.im}) := by
  obtain ⟨i,hi⟩ := hex z₀ hz₀ hz₀im (r z₀) (hrr z₀ hz₀im)
  refine ⟨i,?_⟩
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  apply analytic_roots_eqOn d (hV.inter hU) hconn (hr.mono inter_subset_right)
    ((hf i).mono inter_subset_left) (fun z hz => hrr z hz.2) (fun z hz => hfr i z hz.1)
    (z := z₀) ⟨hz₀,hz₀im⟩ hi.symm
  exact upper_simple h hz₀im hz₀w (hrr z₀ hz₀im)

#print axioms upper_branch_matches_local

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
