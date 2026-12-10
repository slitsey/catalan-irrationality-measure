module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.PairContinuation
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.SheetBounds
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.SheetReflection
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Intervals

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem ordinary_end_forms {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    {L a R : ℝ} (hL : L < a) (hR : a < R) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham : a ≠ -1)
    (IL IR : Fin 9) (hIL : Ioo L a ⊆ e.interval IL) (hIR : Ioo a R ⊆ e.interval IR)
    (k l : Fin 4) (swapLeft : Bool)
    (hLk : Ends.sheet IL k = if swapLeft then l else k)
    (hLl : Ends.sheet IL l = if swapLeft then k else l)
    (hRk : Ends.sheet IR k = if swapLeft then k else l)
    (hRl : Ends.sheet IR l = if swapLeft then l else k) :
    (∃ F G : ℂ → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ AnalyticAt ℂ G (a : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im →
        y k z = F z + G z * (z-a) ^ (1/2 : ℂ) ∧ y l z = F z - G z * (z-a) ^ (1/2 : ℂ)) ∧
    ∀ q r : Fin 4, Ends.sheet IL q = r → Ends.sheet IR q = r → PoleAt 0 a (y q) := by
  obtain ⟨ρ,hρ,hρL,hρR,hρa⟩ := exists_real_disc_radius hL hR ha0
  obtain ⟨A,hA,hb⟩ := upper_sheets_bounded h hy ha0 ha1 ham
  let c : ℝ := if swapLeft then 1 else -1
  have hc : |c| = 1 := by cases swapLeft <;> norm_num [c]
  have hprL : PairPreserved IL k l := by
    cases swapLeft
    · exact Or.inl ⟨hLk,hLl⟩
    · exact Or.inr ⟨hLk,hLl⟩
  have hprR : PairPreserved IR k l := by
    cases swapLeft
    · exact Or.inr ⟨hRk,hRl⟩
    · exact Or.inl ⟨hRk,hRl⟩
  have hgeom (x : ℝ) (hx : (x : ℂ) ∈ ball (a : ℂ) ρ) (hxa : x ≠ a) :=
    real_disc_sides hρL hρR hρa hx hxa
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ → x ≠ a →
      ∃ I : Fin 9, x ∈ e.interval I ∧ x ≠ 0 ∧ PairPreserved I k l := by
    intro x hx hxa
    obtain ⟨hx0,hxL | hxR⟩ := hgeom x hx hxa
    · exact ⟨IL,hIL hxL,hx0,hprL⟩
    · exact ⟨IR,hIR hxR,hx0,hprR⟩
  have htrace : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) ρ → x ≠ a →
      star (y k x - y l x) = (if x < a then -(c : ℂ) else (c : ℂ)) * (y k x - y l x) := by
    intro x hx hxa
    obtain ⟨hx0,hxL | hxR⟩ := hgeom x hx hxa
    · have hk : star (y k x) = y (Ends.sheet IL k) x := by simpa only [starRingEnd_apply] using (hy.y_real IL x (hIL hxL) hx0 k).2
      have hl : star (y l x) = y (Ends.sheet IL l) x := by simpa only [starRingEnd_apply] using (hy.y_real IL x (hIL hxL) hx0 l).2
      rw [if_pos hxL.2,star_sub,hk,hl,hLk,hLl]
      cases swapLeft <;> simp only [c, Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_neg, Complex.ofReal_one, neg_neg] <;> ring
    · have hk : star (y k x) = y (Ends.sheet IR k) x := by simpa only [starRingEnd_apply] using (hy.y_real IR x (hIR hxR) hx0 k).2
      have hl : star (y l x) = y (Ends.sheet IR l) x := by simpa only [starRingEnd_apply] using (hy.y_real IR x (hIR hxR) hx0 l).2
      rw [if_neg (not_lt.mpr hxR.1.le),star_sub,hk,hl,hRk,hRl]
      cases swapLeft <;> simp only [c, Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_neg, Complex.ofReal_one, neg_neg] <;> ring
  refine ⟨bounded_pair_form hy k l hρ hc hreal htrace (hb.mono fun z hz => ⟨hz k,hz l⟩), ?_⟩
  intro q r hqL hqR
  have hH : DifferentiableOn ℂ (reflectedPair (y q) (y r)) (ball (a : ℂ) ρ \ {(a : ℂ)}) := by
    apply sheet_reflected_holo hy q r
    intro x hx hxa
    obtain ⟨hx0,hxL | hxR⟩ := hgeom x hx hxa
    · exact ⟨IL,hIL hxL,hx0,hqL⟩
    · exact ⟨IR,hIR hxR,hx0,hqR⟩
  exact poleAt_of_reflected_residue hρ hH (upper_bounded_subpole (hb.mono fun z hz => hz q))
    (upper_bounded_subpole (hb.mono fun z hz => hz r))

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
