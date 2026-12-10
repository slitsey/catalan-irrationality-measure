module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryOrder
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric

theorem exists_boundary_sorting {P : Parameters} {d : AlgebraicData P}
    {e : CatalanCore.Uniform.Decay.Machine.RH.Ends} (h : QuarticRegular d e)
    (I : Fin 9) {J : Set ℝ} (hJ : IsPreconnected J) (hJn : J.Nonempty)
    (hJI : J ⊆ e.interval I) (hJ0 : ∀ x ∈ J, x ≠ 0) (hJca : ∀ x ∈ J, x ≠ d.ca)
    (hcount : ∀ x ∈ J, Set.ncard {y : ℝ | d.G y x=0}=4)
    (r : Fin 4 → ℂ → ℂ) (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z)) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ x ∈ J,
      (∀ i, (boundaryValue (r (σ i)) x).im=0) ∧
      StrictMono (fun i => (boundaryValue (r (σ i)) x).re) := by
  have hreal (x : ℝ) (hx : x ∈ J) : ∀ i, (boundaryValue (r i) x).im=0 := by
    have hi := boundaryValue_injective_core h r hra hrq hri I (hJI hx) (hJ0 x hx) (hJca x hx)
    obtain ⟨_,_,_,_,_,_,h1,hm⟩ := interval_away_ends e I (hJI hx)
    have hd := h.degree x (by exact_mod_cast hJ0 x hx) (by exact_mod_cast h1) (by exact_mod_cast hm)
    have hex := quartic_roots_exhaust d x (fun k => boundaryValue (r k) x) hd hi
      (fun k => boundaryValue_quartic h I (hJI hx) (hJ0 x hx) (r k) (hra k) (hrq k))
    exact enumeration_real_of_four_real_roots d x _ hi hex (hcount x hx)
  obtain ⟨x,hx⟩ := hJn
  have hi : Function.Injective (fun i => (boundaryValue (r i) x).re) := by
    intro i j he
    apply boundaryValue_injective_core h r hra hrq hri I (hJI hx) (hJ0 x hx) (hJca x hx)
    exact Complex.ext he (by rw [hreal x hx i,hreal x hx j])
  obtain ⟨σ,hσ⟩ := exists_sorting_permutation _ hi
  refine ⟨σ,?_⟩
  intro t ht
  refine ⟨fun i => hreal t ht (σ i),?_⟩
  intro i j hij
  exact boundary_order_propagates h I hJ hJI hJ0 hJca r hra hrq hri (σ i) (σ j)
    hx (hreal x hx (σ i)) (hreal x hx (σ j)) (hσ hij) t ht

#print axioms exists_boundary_sorting
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
