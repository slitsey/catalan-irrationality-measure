module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.Column
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryNoRealPair
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.EndpointMultiplicity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH

theorem oneMatching_pair_across_s2 {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    {i j : Fin 4}
    (hg : HasUpperGerm (r i) e.s₂ ∧ HasUpperGerm (r j) e.s₂)
    (hp : ∀ x ∈ e.interval 4, star (boundaryValue (r i) x)=boundaryValue (r j) x) :
    ∀ x ∈ e.interval 5, star (boundaryValue (r i) x)=boundaryValue (r j) x := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have hgs (k : Fin 4) (hgek : HasUpperGerm (r k) e.s₂) :
      ∀ t ∈ Ioo e.s₁ 1, HasUpperGerm (r k) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans ho3 ht.1)
    rcases lt_trichotomy t e.s₂ with hlt|heq|hgt
    · exact exists_upper_boundary_germ h 4 ⟨ht.1,hlt⟩ ht0 (r k) (hra k) (hrq k)
    · simpa only [heq] using hgek
    · exact exists_upper_boundary_germ h 5 ⟨hgt,ht.2⟩ ht0 (r k) (hra k) (hrq k)
  let s := (e.s₁+e.s₂)/2
  have hs : s ∈ e.interval 4 := by constructor <;> dsimp [s] <;> linarith
  have hsS : s ∈ Ioo e.s₁ 1 := ⟨hs.1,lt_trans hs.2 ho5⟩
  have he : ∀ᶠ t : ℝ in 𝓝 s, star (boundaryValue (r i) t)=boundaryValue (r j) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact hp t ht
  intro x hx
  exact boundary_pair_propagates_with_germs (hgs i hg.1) (hgs j hg.2)
    isPreconnected_Ioo hsS he x ⟨lt_trans ho4 hx.1,hx.2⟩

theorem oneMatching_s2_conjugate_limits {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    {L : Fin 4 → ℂ}
    (hL : ∀ k, Tendsto (r k) (𝓝[{z : ℂ | 0 < z.im}] (e.s₂ : ℂ)) (𝓝 (L k)))
    (i j : Fin 4)
    (hp : ∀ x ∈ e.interval 4, star (boundaryValue (r i) x)=boundaryValue (r j) x) :
    star (L i)=L j := by
  have hs : e.s₁ < e.s₂ := e.order.2.2.2.2.1
  haveI : NeBot (𝓝[e.interval 4] e.s₂) := right_nhdsWithin_Ioo_neBot hs
  have ht (k : Fin 4) : Tendsto (boundaryValue (r k)) (𝓝[e.interval 4] e.s₂) (𝓝 (L k)) := by
    have hg (x : ℝ) (hx : x ∈ e.interval 4) : HasUpperGerm (r k) x :=
      exists_upper_boundary_germ h 4 hx (ne_of_gt (lt_trans e.order.2.2.2.1 hx.1))
        (r k) (hra k) (hrq k)
    have hh := boundary_profile_limit (A := fun _ => 1) (S := e.interval 4)
      (by simpa only [one_mul] using hL k) hg (fun _ _ => continuousAt_const)
    simpa only [one_mul] using hh
  apply tendsto_nhds_unique ((continuous_star.tendsto (L i)).comp (ht i))
  apply (ht j).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hp x hx).symm

theorem oneMatching_one_interval_pair_alternative {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (hc : ∀ x ∈ Ioo 0 e.s₁, ∀ k,
      star (boundaryValue (r k) x)=boundaryValue (r ((Equiv.swap (0 : Fin 4) 1) k)) x)
    : (∀ x ∈ e.interval 5, star (boundaryValue (r 0) x)=boundaryValue (r 1) x) ∨
      (∀ x ∈ e.interval 5, star (boundaryValue (r 2) x)=boundaryValue (r 3) x) := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have ha0 : e.s₂ ≠ 0 := ne_of_gt (lt_trans ho3 ho4)
  have ha1 : e.s₂ ≠ 1 := ne_of_lt ho5
  have ham : e.s₂ ≠ -1 := by linarith
  choose L hroot hL using fun k => upper_root_end_limit h e.s₂ ha0 ha1 ham (r k)
    (hra k).continuousOn (hrq k)
  have hp01 (x : ℝ) (hx : x ∈ e.interval 4) := oneMatching_column_first_pair h r hra hrq hri hc hx
  have hp23 (x : ℝ) (hx : x ∈ e.interval 4) := oneMatching_column_second_pair h r hra hrq hri hc hx
  have hl01 := oneMatching_s2_conjugate_limits h r hra hrq hL 0 1 (fun x hx => hp01 x hx)
  have hl23 := oneMatching_s2_conjugate_limits h r hra hrq hL 2 3 (fun x hx => hp23 x hx)
  have hsimple (k : Fin 4) (hn : (L k).im ≠ 0) : d.Gy (L k) e.s₂ ≠ 0 := by
    intro hs
    have he := simple_end_double_root_real h e.s₂ (by simp) (L k) (hroot k) hs
    have hi := congrArg Complex.im he
    simp only [Complex.star_def,Complex.conj_im] at hi
    exact hn (by linarith)
  have hn_partner (i j : Fin 4) (he : star (L i)=L j) (hn : (L i).im ≠ 0) :
      (L j).im ≠ 0 := by
    have hi := congrArg Complex.im he
    simp only [Complex.star_def,Complex.conj_im] at hi
    intro hz
    exact hn (by linarith)
  by_cases hn0 : (L 0).im=0
  · have hreal : star (L 0)=L 0 := by apply Complex.ext <;> simp [hn0]
    have he : L 0=L 1 := hreal.symm.trans hl01
    have hf := quartic_limit_factorization h e.s₂ r hrq hri L hL
    have hs2 := simple_end_remaining_limits_simple h e.s₂ (by simp) L hroot hf he 2
      (by decide) (by decide)
    have hn2 : (L 2).im ≠ 0 := by
      intro hz
      have hnear := simple_upper_limit_real_near d (hL 2) (hroot 2) hs2 hz (hrq 2)
      haveI : NeBot (𝓝[e.interval 4] e.s₂) := right_nhdsWithin_Ioo_neBot ho4
      have hm : ∀ᶠ x : ℝ in 𝓝[e.interval 4] e.s₂, x ∈ e.interval 4 := self_mem_nhdsWithin
      have hca : ∀ᶠ x : ℝ in 𝓝[e.interval 4] e.s₂, x ≠ d.ca :=
        (eventually_ne_nhds (ne_of_gt h.ca_between.2)).filter_mono nhdsWithin_le_nhds
      obtain ⟨x,hx,hxca,hxr⟩ := (hm.and (hca.and (hnear.filter_mono nhdsWithin_le_nhds))).exists
      have hx0 : x ≠ 0 := ne_of_gt (lt_trans ho3 hx.1)
      have hn := boundary_real_index_count h r hra hrq hri 4 hx hx0 hxca
      change Set.ncard {i : Fin 4 | (boundaryValue (r i) x).im=0}=0 at hn
      have hp : 0 < Set.ncard {i : Fin 4 | (boundaryValue (r i) x).im=0} :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨2,hxr⟩
      omega
    right
    apply oneMatching_pair_across_s2 h r hra hrq
      ⟨simple_upper_limit_germ d (hL 2) (hroot 2) hs2 (hrq 2),
        simple_upper_limit_germ d (hL 3) (hroot 3) (hsimple 3 (hn_partner 2 3 hl23 hn2)) (hrq 3)⟩
    exact fun x hx => hp23 x hx
  · left
    apply oneMatching_pair_across_s2 h r hra hrq
      ⟨simple_upper_limit_germ d (hL 0) (hroot 0) (hsimple 0 hn0) (hrq 0),
        simple_upper_limit_germ d (hL 1) (hroot 1) (hsimple 1 (hn_partner 0 1 hl01 hn0)) (hrq 1)⟩
    exact fun x hx => hp01 x hx

#print axioms oneMatching_one_interval_pair_alternative

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

