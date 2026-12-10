module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.Zero
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.EndpointMultiplicity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH

theorem oneMatching_s1_trace_limit {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    {L : Fin 4 → ℂ}
    (hL : ∀ k, Tendsto (r k) (𝓝[{z : ℂ | 0 < z.im}] (e.s₁ : ℂ)) (𝓝 (L k)))
    (k : Fin 4) : Tendsto (boundaryValue (r k)) (𝓝[Ioo 0 e.s₁] e.s₁) (𝓝 (L k)) := by
  have hg (x : ℝ) (hx : x ∈ Ioo 0 e.s₁) : HasUpperGerm (r k) x := by
    have hxI : x ∈ e.interval 3 := ⟨lt_trans e.order.2.2.1 hx.1,hx.2⟩
    exact exists_upper_boundary_germ h 3 hxI (ne_of_gt hx.1) (r k) (hra k) (hrq k)
  have ht := boundary_profile_limit (A := fun _ => 1) (S := Ioo 0 e.s₁)
    (by simpa only [one_mul] using hL k) hg (fun _ _ => continuousAt_const)
  simpa only [one_mul] using ht

theorem oneMatching_s1_limit_relations {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    {L : Fin 4 → ℂ}
    (hL : ∀ k, Tendsto (r k) (𝓝[{z : ℂ | 0 < z.im}] (e.s₁ : ℂ)) (𝓝 (L k)))
    (hc : ∀ x ∈ Ioo 0 e.s₁, ∀ k,
      star (boundaryValue (r k) x)=boundaryValue (r ((Equiv.swap (0 : Fin 4) 1) k)) x) :
    star (L 0)=L 1 ∧ (L 2).im=0 ∧ (L 3).im=0 := by
  have hs : 0 < e.s₁ := e.order.2.2.2.1
  haveI : NeBot (𝓝[Ioo 0 e.s₁] e.s₁) := right_nhdsWithin_Ioo_neBot hs
  have hrel (k : Fin 4) : star (L k)=L ((Equiv.swap (0 : Fin 4) 1) k) := by
    apply tendsto_nhds_unique ((continuous_star.tendsto (L k)).comp (oneMatching_s1_trace_limit h r hra hrq hL k))
    apply (oneMatching_s1_trace_limit h r hra hrq hL ((Equiv.swap (0 : Fin 4) 1) k)).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hc x hx k).symm
  have h01 : star (L 0)=L 1 := by simpa [Equiv.swap_apply_def] using hrel 0
  have h22 : star (L 2)=L 2 := by simpa [Equiv.swap_apply_def] using hrel 2
  have h33 : star (L 3)=L 3 := by simpa [Equiv.swap_apply_def] using hrel 3
  have hi2 := congrArg Complex.im h22
  have hi3 := congrArg Complex.im h33
  simp only [Complex.star_def,Complex.conj_im] at hi2 hi3
  exact ⟨h01,by linarith,by linarith⟩

theorem oneMatching_s1_limit_zero_nonreal {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    {L : Fin 4 → ℂ} (hroot : ∀ k, d.G (L k) e.s₁=0)
    (hL : ∀ k, Tendsto (r k) (𝓝[{z : ℂ | 0 < z.im}] (e.s₁ : ℂ)) (𝓝 (L k)))
    (hc : ∀ x ∈ Ioo 0 e.s₁, ∀ k,
      star (boundaryValue (r k) x)=boundaryValue (r ((Equiv.swap (0 : Fin 4) 1) k)) x) :
    (L 0).im ≠ 0 := by
  intro him0
  obtain ⟨h01,him2,him3⟩ := oneMatching_s1_limit_relations h r hra hrq hL hc
  have hreal : star (L 0)=L 0 := by apply Complex.ext <;> simp [him0]
  have he : L 0=L 1 := hreal.symm.trans h01
  have hf := quartic_limit_factorization h e.s₁ r hrq hri L hL
  have hsimple := simple_end_remaining_limits_simple h e.s₁ (by simp) L hroot hf he 2
    (by decide) (by decide)
  have hnear := simple_upper_limit_real_near d (hL 2) (hroot 2) hsimple him2 (hrq 2)
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  haveI : NeBot (𝓝[e.interval 4] e.s₁) := left_nhdsWithin_Ioo_neBot ho4
  have hm : ∀ᶠ x : ℝ in 𝓝[e.interval 4] e.s₁, x ∈ e.interval 4 := self_mem_nhdsWithin
  have hca : ∀ᶠ x : ℝ in 𝓝[e.interval 4] e.s₁, x ≠ d.ca :=
    (eventually_ne_nhds (ne_of_lt h.ca_between.1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,hxca,hxr⟩ := (hm.and (hca.and (hnear.filter_mono nhdsWithin_le_nhds))).exists
  have hx0 : x ≠ 0 := ne_of_gt (lt_trans ho3 hx.1)
  have hn := boundary_real_index_count h r hra hrq hri 4 hx hx0 hxca
  change Set.ncard {i : Fin 4 | (boundaryValue (r i) x).im=0}=0 at hn
  have hp : 0 < Set.ncard {i : Fin 4 | (boundaryValue (r i) x).im=0} :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨2,hxr⟩
  omega

theorem oneMatching_s1_pair_germs {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (hc : ∀ x ∈ Ioo 0 e.s₁, ∀ k,
      star (boundaryValue (r k) x)=boundaryValue (r ((Equiv.swap (0 : Fin 4) 1) k)) x) :
    HasUpperGerm (r 0) e.s₁ ∧ HasUpperGerm (r 1) e.s₁ := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have ha0 : e.s₁ ≠ 0 := ne_of_gt ho3
  have ha1 : e.s₁ ≠ 1 := ne_of_lt (lt_trans ho4 ho5)
  have ham : e.s₁ ≠ -1 := by linarith
  choose L hroot hL using fun k => upper_root_end_limit h e.s₁ ha0 ha1 ham (r k)
    (hra k).continuousOn (hrq k)
  have hn0 := oneMatching_s1_limit_zero_nonreal h r hra hrq hri hroot hL hc
  have h01 := (oneMatching_s1_limit_relations h r hra hrq hL hc).1
  have hn1 : (L 1).im ≠ 0 := by
    have hi := congrArg Complex.im h01
    simp only [Complex.star_def,Complex.conj_im] at hi
    intro hz
    exact hn0 (by linarith)
  have hs (k : Fin 4) (hk : (L k).im ≠ 0) : d.Gy (L k) e.s₁ ≠ 0 := by
    intro hz
    have he := simple_end_double_root_real h e.s₁ (by simp) (L k) (hroot k) hz
    have hi := congrArg Complex.im he
    simp only [Complex.star_def,Complex.conj_im] at hi
    exact hk (by linarith)
  exact ⟨simple_upper_limit_germ d (hL 0) (hroot 0) (hs 0 hn0) (hrq 0),
    simple_upper_limit_germ d (hL 1) (hroot 1) (hs 1 hn1) (hrq 1)⟩

#print axioms oneMatching_s1_pair_germs

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
