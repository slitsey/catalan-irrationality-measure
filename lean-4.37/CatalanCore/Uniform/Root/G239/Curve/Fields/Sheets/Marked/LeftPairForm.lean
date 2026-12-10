module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.PairForm
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ExtensionGerm
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryCounting
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.QuarticBounds
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH
open CatalanCore.Uniform.Root.G239.Curve.EndsProof

theorem left_endpoint_pair_form {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (hconj : ∀ x ∈ e.interval 1, ∀ i,
      star (boundaryValue (r i) x)=boundaryValue (r (Equiv.swap 0 2 i)) x) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A (e.uL : ℂ) ∧ AnalyticAt ℂ B (e.uL : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (e.uL : ℂ), 0 ≤ z.im →
        upperExtension (r 0) z=A z+B z*(z-e.uL)^(1/2 : ℂ) ∧
        upperExtension (r 2) z=A z-B z*(z-e.uL)^(1/2 : ℂ) := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  let ρ : ℝ := (-1-e.uL)/2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hball (x : ℝ) (hx : (x : ℂ) ∈ ball (e.uL : ℂ) ρ \ {(e.uL : ℂ)}) : x ≠ e.uL ∧ x < -1 := by
    have hn : x ≠ e.uL := by intro he; apply hx.2; simp only [he,Set.mem_singleton_iff]
    have hd : |x-e.uL| < ρ := by
      simpa only [Metric.mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hx.1
    have hh := (abs_lt.mp hd).2
    exact ⟨hn,by dsimp [ρ] at hh; linarith⟩
  have hIx (x : ℝ) (hx : (x : ℂ) ∈ ball (e.uL : ℂ) ρ \ {(e.uL : ℂ)}) :
      ∃ I : Fin 9, x ∈ e.interval I ∧ x ≠ 0 := by
    have hi := hball x hx
    have hz : x ≠ 0 := by intro he; rw [he] at hi; linarith [hi.2]
    rcases lt_or_gt_of_ne hi.1 with hxL|hxR
    · exact ⟨0,hxL,hz⟩
    · exact ⟨1,⟨hxR,hi.2⟩,hz⟩
  have hstarL (x : ℝ) (hx : x < e.uL) (i : Fin 4) : star (boundaryValue (r i) x)=boundaryValue (r i) x := by
    have hz : x ≠ 0 := by intro he; rw [he] at hx; linarith
    have hca : x ≠ d.ca := by intro he; rw [he] at hx; have hh := h.ca_between.1; linarith
    have hc : Set.ncard {i : Fin 4 | (boundaryValue (r i) x).im=0}=4 := by
      simpa using boundary_real_index_count h r hra hrq hri 0 hx hz hca
    have hA : {i : Fin 4 | (boundaryValue (r i) x).im=0}=Set.univ :=
      (Set.eq_univ_iff_ncard _).mpr (by simpa using hc)
    have him : (boundaryValue (r i) x).im=0 := by change i ∈ {i : Fin 4 | (boundaryValue (r i) x).im=0}; rw [hA]; trivial
    apply Complex.ext <;> simp [him]
  have hgerm (i : Fin 4) (x : ℝ) (hx : (x : ℂ) ∈ ball (e.uL : ℂ) ρ \ {(e.uL : ℂ)}) :
      UpperGerm (upperExtension (r i)) x := by
    obtain ⟨I,hIx,hx0⟩ := hIx x hx
    exact upper_extension_upper_germ (exists_upper_boundary_germ h I hIx hx0 (r i) (hra i) (hrq i))
  have hsum (x : ℝ) (hx : (x : ℂ) ∈ ball (e.uL : ℂ) ρ \ {(e.uL : ℂ)}) :
      star (upperExtension (r 0) x+upperExtension (r 2) x)=upperExtension (r 0) x+upperExtension (r 2) x := by
    simp only [upper_extension_real_value]
    by_cases hl : x < e.uL
    · rw [star_add,hstarL x hl 0,hstarL x hl 2]
    · have hx1 : x ∈ e.interval 1 := ⟨lt_of_le_of_ne (le_of_not_gt hl) (hball x hx).1.symm,(hball x hx).2⟩
      have h02 := hconj x hx1 0
      have h20 := hconj x hx1 2
      simp only [Equiv.swap_apply_left,Equiv.swap_apply_right] at h02 h20
      rw [star_add,h02,h20]
      ring
  have hdiff (x : ℝ) (hx : (x : ℂ) ∈ ball (e.uL : ℂ) ρ \ {(e.uL : ℂ)}) :
      star (upperExtension (r 0) x-upperExtension (r 2) x)=
        (if x < e.uL then -((-1 : ℝ) : ℂ) else ((-1 : ℝ) : ℂ))*(upperExtension (r 0) x-upperExtension (r 2) x) := by
    simp only [upper_extension_real_value]
    by_cases hl : x < e.uL
    · rw [if_pos hl,star_sub,hstarL x hl 0,hstarL x hl 2]
      norm_num
    · have hx1 : x ∈ e.interval 1 := ⟨lt_of_le_of_ne (le_of_not_gt hl) (hball x hx).1.symm,(hball x hx).2⟩
      have h02 := hconj x hx1 0
      have h20 := hconj x hx1 2
      simp only [Equiv.swap_apply_left,Equiv.swap_apply_right] at h02 h20
      rw [if_neg hl,star_sub,h02,h20]
      push_cast
      ring
  have hz : (e.uL : ℂ) ≠ 0 := by exact_mod_cast (show e.uL ≠ 0 by linarith)
  have h1 : (e.uL : ℂ) ≠ 1 := by exact_mod_cast (show e.uL ≠ 1 by linarith)
  have hm : (e.uL : ℂ) ≠ -1 := by exact_mod_cast ho0.ne
  obtain ⟨M,hM,hb⟩ := quartic_roots_bounded h hz h1 hm
  have hbound : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (e.uL : ℂ),
      ‖upperExtension (r 0) z‖ ≤ M ∧ ‖upperExtension (r 2) z‖ ≤ M := by
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzi
    rw [upperExtension_upper (r 0) hzi,upperExtension_upper (r 2) hzi]
    exact ⟨hz _ (hrq 0 z hzi),hz _ (hrq 2 z hzi)⟩
  exact bounded_pair_form_of_traces hρ (by norm_num : |(-1 : ℝ)|=1)
    (upper_extension_holo (hra 0)) (upper_extension_holo (hra 2))
    (fun x hx => ⟨hgerm 0 x hx,hgerm 2 x hx⟩) hsum hdiff hbound

#print axioms left_endpoint_pair_form
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked