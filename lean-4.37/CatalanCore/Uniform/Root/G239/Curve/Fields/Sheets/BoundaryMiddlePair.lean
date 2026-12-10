module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryMiddleLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryNoRealPair

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_middle_first_pair {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    {x : ℝ} (hx : x ∈ e.interval 4) :
    star (boundaryValue (y 0) x)=boundaryValue (y 1) x := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have ha0 : e.s₂ ≠ 0 := ne_of_gt (lt_trans ho3 ho4)
  have ha1 : e.s₂ ≠ 1 := ne_of_lt ho5
  have ham : e.s₂ ≠ -1 := by linarith
  choose L hroot hL using fun k => upper_root_end_limit h e.s₂ ha0 ha1 ham (y k)
    (hy.analytic k).continuousOn (hy.quartic k)
  have hn0 := boundary_s2_limit_zero_nonreal h hy hroot hL
  have hl01 := (boundary_s2_limit_relations h hy hL).1
  have hn1 : (L 1).im ≠ 0 := by
    have he := congrArg Complex.im hl01
    simp only [Complex.star_def,Complex.conj_im] at he
    intro hn
    exact hn0 (by linarith)
  have hsimple (k : Fin 4) (hn : (L k).im ≠ 0) : d.Gy (L k) e.s₂ ≠ 0 := by
    intro hs
    have hr := simple_end_double_root_real h e.s₂ (by simp) (L k) (hroot k) hs
    have hi := congrArg Complex.im hr
    simp only [Complex.star_def,Complex.conj_im] at hi
    exact hn (by linarith)
  have hg0 := simple_upper_limit_germ d (hL 0) (hroot 0) (hsimple 0 hn0) (hy.quartic 0)
  have hg1 := simple_upper_limit_germ d (hL 1) (hroot 1) (hsimple 1 hn1) (hy.quartic 1)
  have hg (k : Fin 4) (hgek : HasUpperGerm (y k) e.s₂) :
      ∀ t ∈ Ioo e.s₁ 1, HasUpperGerm (y k) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans ho3 ht.1)
    rcases lt_trichotomy t e.s₂ with hlt|heq|hgt
    · exact exists_upper_boundary_germ h 4 ⟨ht.1,hlt⟩ ht0 (y k) (hy.analytic k) (hy.quartic k)
    · simpa only [heq] using hgek
    · exact exists_upper_boundary_germ h 5 ⟨hgt,ht.2⟩ ht0 (y k) (hy.analytic k) (hy.quartic k)
  let s := (e.s₂+1)/2
  have hs5 : s ∈ e.interval 5 := by constructor <;> dsimp [s] <;> linarith
  have hsS : s ∈ Ioo e.s₁ 1 := ⟨lt_trans ho4 hs5.1,hs5.2⟩
  have he : ∀ᶠ t : ℝ in 𝓝 s, star (boundaryValue (y 0) t)=boundaryValue (y 1) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs5] with t ht
    exact boundary_one_interval_swap h hy ht 0
  exact boundary_pair_propagates_with_germs (hg 0 hg0) (hg 1 hg1)
    isPreconnected_Ioo hsS he x ⟨hx.1,lt_trans hx.2 ho5⟩

theorem boundary_middle_interval_swap {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    {x : ℝ} (hx : x ∈ e.interval 4) (k : Fin 4) :
    (starRingEnd ℂ) (boundaryValue (y k) x)=boundaryValue (y (Ends.sheet 4 k)) x := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  let s := (e.s₁+d.ca)/2
  have hs : s ∈ e.interval 4 := by
    constructor <;> dsimp [s] <;> linarith [h.ca_between.1,h.ca_between.2]
  have hs0 : s ≠ 0 := ne_of_gt (lt_trans ho3 hs.1)
  have hsca : s ≠ d.ca := by dsimp [s]; linarith [h.ca_between.1]
  have hc := boundary_real_indices_count h hy 4 hs hs0 hsca
  change Set.ncard {i : Fin 4 | (boundaryValue (y i) s).im=0}=0 at hc
  have hn (i : Fin 4) : (boundaryValue (y i) s).im ≠ 0 := by
    intro hi
    have hp : 0 < Set.ncard {i : Fin 4 | (boundaryValue (y i) s).im=0} :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨i,hi⟩
    omega
  have h23 := (conjugate_second_pair_of_no_real (fun i => boundaryValue (y i) s)
    (boundaryValue_injective h hy 4 hs hs0 hsca)
    (fun i => (boundary_conjugate_index h hy 4 hs hs0 hsca i).exists) hn
    (boundary_middle_first_pair h hy hs)).1
  have hsub : e.interval 4 ⊆ e.interval 4 ∩ {t : ℝ | t ≠ 0} := by
    intro t ht
    exact ⟨ht,ne_of_gt (lt_trans ho3 ht.1)⟩
  have h23x := boundary_pair_on_connected_interval h hy 4 isOpen_Ioo isPreconnected_Ioo
    hsub 2 3 hs hsca h23 x hx
  have h01x := boundary_middle_first_pair h hy hx
  have h10x : star (boundaryValue (y 1) x)=boundaryValue (y 0) x := by rw [← h01x,star_star]
  have h32x : star (boundaryValue (y 3) x)=boundaryValue (y 2) x := by rw [← h23x,star_star]
  rw [starRingEnd_apply]
  fin_cases k
  · simpa [Ends.sheet,Equiv.Perm.mul_apply,Equiv.swap_apply_def] using h01x
  · simpa [Ends.sheet,Equiv.Perm.mul_apply,Equiv.swap_apply_def] using h10x
  · simpa [Ends.sheet,Equiv.Perm.mul_apply,Equiv.swap_apply_def] using h23x
  · simpa [Ends.sheet,Equiv.Perm.mul_apply,Equiv.swap_apply_def] using h32x

#print axioms boundary_middle_interval_swap

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
