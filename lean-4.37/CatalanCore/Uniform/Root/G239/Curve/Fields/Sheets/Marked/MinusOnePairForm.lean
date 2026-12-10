module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ReciprocalPairForm
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.EscapePole
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryReality
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem minus_one_inverse_pair_form {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (hconj : ∀ x ∈ e.interval 1, ∀ i,
      star (boundaryValue (r i) x)=boundaryValue (r (Equiv.swap 0 2 i)) x)
    (hn : ∀ x ∈ e.interval 1, (boundaryValue (r 0) x).im ≠ 0 ∧ (boundaryValue (r 2) x).im ≠ 0) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A (-1 : ℂ) ∧ AnalyticAt ℂ B (-1 : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (-1 : ℂ), 0 ≤ z.im →
        (upperExtension (r 0) z)⁻¹=A z+B z*(z+1)^(1/2 : ℂ) ∧
        (upperExtension (r 2) z)⁻¹=A z-B z*(z+1)^(1/2 : ℂ) := by
  let a : ℝ := -1
  have hL : e.uL < a := e.order.1
  have hR : a < e.cb := e.order.2.1
  let ρ : ℝ := min ((a-e.uL)/2) ((e.cb-a)/2)
  have hρ : 0 < ρ := by dsimp [ρ]; apply lt_min <;> linarith
  have hball (x : ℝ) (hx : (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)}) :
      e.uL < x ∧ x < e.cb ∧ x ≠ a := by
    have hd : |x-a| < ρ := by
      simpa only [Metric.mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hx.1
    have hlow := (abs_lt.mp hd).1
    have hhigh := (abs_lt.mp hd).2
    have hρL : ρ ≤ (a-e.uL)/2 := min_le_left _ _
    have hρR : ρ ≤ (e.cb-a)/2 := min_le_right _ _
    refine ⟨by linarith,by linarith,?_⟩
    intro he; apply hx.2; simp only [he,Set.mem_singleton_iff]
  have hzero (x : ℝ) (hx : (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)}) : x ≠ 0 := by
    intro he
    have hh := (hball x hx).2.1
    rw [he] at hh
    linarith [e.order.2.2.1]
  have hIx (x : ℝ) (hx : (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)}) : ∃ I : Fin 9, x ∈ e.interval I := by
    have hh := hball x hx
    rcases lt_or_gt_of_ne hh.2.2 with hl|hr
    · exact ⟨1,hh.1,hl⟩
    · exact ⟨2,hr,hh.2.1⟩
  have hgr (i : Fin 4) (x : ℝ) (hx : (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)}) : HasUpperGerm (r i) x := by
    obtain ⟨I,hI⟩ := hIx x hx
    exact exists_upper_boundary_germ h I hI (hzero x hx) (r i) (hra i) (hrq i)
  have htrace (x : ℝ) (hx : (x : ℂ) ∈ ball (a : ℂ) ρ \ {(a : ℂ)}) :
      if x < a then star (boundaryValue (r 0) x)=boundaryValue (r 2) x ∧ star (boundaryValue (r 2) x)=boundaryValue (r 0) x
      else star (boundaryValue (r 0) x)=boundaryValue (r 0) x ∧ star (boundaryValue (r 2) x)=boundaryValue (r 2) x := by
    by_cases hl : x < a
    · rw [if_pos hl]
      have hx1 : x ∈ e.interval 1 := ⟨(hball x hx).1,hl⟩
      exact ⟨by simpa only [Equiv.swap_apply_left] using hconj x hx1 0,
        by simpa only [Equiv.swap_apply_right] using hconj x hx1 2⟩
    · rw [if_neg hl]
      have hx2 : x ∈ e.interval 2 := ⟨lt_of_le_of_ne (le_of_not_gt hl) (hball x hx).2.2.symm,(hball x hx).2.1⟩
      have hxca : x ≠ d.ca := by
        intro he; have hh := (hball x hx).2.1; rw [he] at hh
        have hs := e.order.2.2.2.1; have hca := h.ca_between.1; linarith [e.order.2.2.1]
      have hr := boundary_all_real_of_count_four_core h r hra hrq hri 2 hx2 (hzero x hx) hxca (by decide)
      constructor <;> apply Complex.ext <;> simp [hr]
  have hr0 := (minus_one_nonreal_branch_escapes h (r 0) (hra 0) (hrq 0) (fun x hx => (hn x hx).1)).1
  have hr2 := (minus_one_nonreal_branch_escapes h (r 2) (hra 2) (hrq 2) (fun x hx => (hn x hx).2)).1
  have hr0' : Tendsto (r 0) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (Bornology.cobounded ℂ) := by
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hr0
  have hr2' : Tendsto (r 2) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (Bornology.cobounded ℂ) := by
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hr2
  simpa only [a,Complex.ofReal_neg,Complex.ofReal_one,sub_neg_eq_add] using
    reciprocal_pair_form_from_traces hρ (hra 0) (hra 2) hr0' hr2' (hgr 0) (hgr 2) htrace

#print axioms minus_one_inverse_pair_form
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked