module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RealEnumeration
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryRank
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric

theorem exists_sorting_permutation {n : ℕ} (f : Fin n → ℝ) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (fun i => f (σ i)) := by
  letI : Finite (Set.range f) := (Set.finite_range f).to_subtype
  letI : Fintype (Set.range f) := Fintype.ofFinite _
  let u : Fin n ≃ Set.range f := Equiv.ofInjective f hf
  have hcard : Fintype.card (Set.range f) = n := (Fintype.card_congr u.symm).trans (Fintype.card_fin n)
  let e : Fin n ≃o Set.range f := Fintype.orderIsoFinOfCardEq (Set.range f) hcard
  refine ⟨e.toEquiv.trans u.symm,?_⟩
  have he (i : Fin n) : f ((e.toEquiv.trans u.symm) i) = (e i).val := by
    change (u (u.symm (e i))).val = (e i).val
    rw [u.apply_symm_apply]
  intro i j hij
  change f ((e.toEquiv.trans u.symm) i) < f ((e.toEquiv.trans u.symm) j)
  rw [he i,he j]
  exact e.strictMono hij
theorem boundary_order_propagates {P : Parameters} {d : AlgebraicData P} {e : CatalanCore.Uniform.Decay.Machine.RH.Ends}
    (h : QuarticRegular d e) (I : Fin 9) {J : Set ℝ} (hJ : IsPreconnected J)
    (hJI : J ⊆ e.interval I) (hJ0 : ∀ x ∈ J, x ≠ 0) (hJca : ∀ x ∈ J, x ≠ d.ca)
    (r : Fin 4 → ℂ → ℂ) (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z = 0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (i j : Fin 4) {x : ℝ} (hx : x ∈ J) (hxi : (boundaryValue (r i) x).im = 0)
    (hxj : (boundaryValue (r j) x).im = 0)
    (horder : (boundaryValue (r i) x).re < (boundaryValue (r j) x).re) :
    ∀ t ∈ J, (boundaryValue (r i) t).re < (boundaryValue (r j) t).re := by
  have hij : i ≠ j := by intro he; subst j; exact (lt_irrefl _ horder)
  have hreal (k : Fin 4) (hk : (boundaryValue (r k) x).im = 0) (t : ℝ) (ht : t ∈ J) :
      (boundaryValue (r k) t).im = 0 :=
    (boundary_reality_constant h I hJ hJI hJ0 hJca (r k) (hra k) (hrq k) hx ht).mp hk
  have hc (k : Fin 4) : ContinuousOn (fun t : ℝ => (boundaryValue (r k) t).re) J := by
    intro t ht
    obtain ⟨F,hF,he⟩ := exists_upper_boundary_germ h I (hJI ht) (hJ0 t ht) (r k) (hra k) (hrq k)
    exact (Complex.continuous_re.continuousAt.comp (boundaryValue_real_analytic hF he).continuousAt).continuousWithinAt
  have hn (t : ℝ) (ht : t ∈ J) : (boundaryValue (r j) t).re-(boundaryValue (r i) t).re ≠ 0 := by
    intro he
    apply hij
    apply boundaryValue_injective_core h r hra hrq hri I (hJI ht) (hJ0 t ht) (hJca t ht)
    apply Complex.ext
    · linarith
    · rw [hreal i hxi t ht,hreal j hxj t ht]
  intro t ht
  have hh := hJ.lt_of_ne ((hc j).sub (hc i)) hn ⟨x,hx,sub_pos.mpr horder⟩ ht
  exact sub_pos.mp hh
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked




