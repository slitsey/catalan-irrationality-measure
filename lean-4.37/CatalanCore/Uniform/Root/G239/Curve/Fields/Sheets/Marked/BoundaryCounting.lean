module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.NonrealPair
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryRoots
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Set Complex CatalanMeasure.Parametric

theorem boundary_real_index_count {P : Parameters} {d : AlgebraicData P}
    {e : CatalanCore.Uniform.Decay.Machine.RH.Ends} (h : QuarticRegular d e)
    (r : Fin 4 → ℂ → ℂ) (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (hxca : x ≠ d.ca) :
    Set.ncard {i : Fin 4 | (boundaryValue (r i) x).im=0}=
      (![4,2,4,2,0,2,4,2,4] : Fin 9 → ℕ) I := by
  have hi := boundaryValue_injective_core h r hra hrq hri I hx hx0 hxca
  obtain ⟨_,_,_,_,_,_,h1,hm⟩ := interval_away_ends e I hx
  have hd := h.degree x (by exact_mod_cast hx0) (by exact_mod_cast h1) (by exact_mod_cast hm)
  have hex := quartic_roots_exhaust d x (fun k => boundaryValue (r k) x) hd hi
    (fun k => boundaryValue_quartic h I hx hx0 (r k) (hra k) (hrq k))
  rw [← real_root_count_eq_real_index_count d x _ hi hex]
  exact h.real_root_counts I x hx hx0 hxca

#print axioms boundary_real_index_count
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
