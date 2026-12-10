module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.ColumnSeed
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryNoRealPair
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.EndpointMultiplicity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH

theorem oneMatching_column_first_pair {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (hc : ∀ x ∈ Ioo 0 e.s₁, ∀ k,
      star (boundaryValue (r k) x)=boundaryValue (r ((Equiv.swap (0 : Fin 4) 1) k)) x)
    {x : ℝ} (hx : x ∈ e.interval 4) :
    star (boundaryValue (r 0) x)=boundaryValue (r 1) x := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  obtain ⟨hg0,hg1⟩ := oneMatching_s1_pair_germs h r hra hrq hri hc
  have hg (k : Fin 4) (hgek : HasUpperGerm (r k) e.s₁) :
      ∀ t ∈ Ioo 0 e.s₂, HasUpperGerm (r k) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    rcases lt_trichotomy t e.s₁ with hlt|heq|hgt
    · exact exists_upper_boundary_germ h 3 ⟨lt_trans ho2 ht.1,hlt⟩ ht0 (r k) (hra k) (hrq k)
    · simpa only [heq] using hgek
    · exact exists_upper_boundary_germ h 4 ⟨hgt,ht.2⟩ ht0 (r k) (hra k) (hrq k)
  let s := e.s₁/2
  have hs : s ∈ Ioo 0 e.s₁ := by constructor <;> dsimp [s] <;> linarith
  have hsS : s ∈ Ioo 0 e.s₂ := ⟨hs.1,lt_trans hs.2 ho4⟩
  have he : ∀ᶠ t : ℝ in 𝓝 s, star (boundaryValue (r 0) t)=boundaryValue (r 1) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    simpa [Equiv.swap_apply_def] using hc t ht 0
  exact boundary_pair_propagates_with_germs (hg 0 hg0) (hg 1 hg1)
    isPreconnected_Ioo hsS he x ⟨lt_trans ho3 hx.1,hx.2⟩

theorem oneMatching_column_second_pair {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (hc : ∀ x ∈ Ioo 0 e.s₁, ∀ k,
      star (boundaryValue (r k) x)=boundaryValue (r ((Equiv.swap (0 : Fin 4) 1) k)) x)
    {x : ℝ} (hx : x ∈ e.interval 4) :
    star (boundaryValue (r 2) x)=boundaryValue (r 3) x := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have h23 (t : ℝ) (ht : t ∈ e.interval 4) (htca : t ≠ d.ca) :
      star (boundaryValue (r 2) t)=boundaryValue (r 3) t := by
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans ho3 ht.1)
    have hn := boundary_real_index_count h r hra hrq hri 4 ht ht0 htca
    change Set.ncard {i : Fin 4 | (boundaryValue (r i) t).im=0}=0 at hn
    have hnone (i : Fin 4) : (boundaryValue (r i) t).im ≠ 0 := by
      intro hi
      have hp : 0 < Set.ncard {j : Fin 4 | (boundaryValue (r j) t).im=0} :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨i,hi⟩
      omega
    exact (conjugate_second_pair_of_no_real (fun i => boundaryValue (r i) t)
      (boundaryValue_injective_core h r hra hrq hri 4 ht ht0 htca)
      (fun i => (boundary_conjugate_index_core h r hra hrq hri 4 ht ht0 htca i).exists)
      hnone (oneMatching_column_first_pair h r hra hrq hri hc ht)).1
  let s := (e.s₁+d.ca)/2
  have hs : s ∈ e.interval 4 := by
    constructor <;> dsimp [s] <;> linarith [h.ca_between.1,h.ca_between.2]
  have hsca : s ≠ d.ca := by dsimp [s]; linarith [h.ca_between.1]
  have he : ∀ᶠ t : ℝ in 𝓝 s, star (boundaryValue (r 2) t)=boundaryValue (r 3) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs,eventually_ne_nhds hsca] with t ht htca
    exact h23 t ht htca
  have hg (k : Fin 4) (t : ℝ) (ht : t ∈ e.interval 4) : HasUpperGerm (r k) t :=
    exists_upper_boundary_germ h 4 ht (ne_of_gt (lt_trans ho3 ht.1)) (r k) (hra k) (hrq k)
  exact boundary_pair_propagates_with_germs (hg 2) (hg 3) isPreconnected_Ioo hs he x hx

#print axioms oneMatching_column_first_pair
#print axioms oneMatching_column_second_pair

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
