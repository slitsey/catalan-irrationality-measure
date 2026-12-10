module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.BetaOrder.Endpoint
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem oneMatching_beta_order_through_m1 {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (hinfty : ∀ k, Tendsto (fun z : ℂ => z*r k z) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ)))
    (ho : ∀ x ∈ e.interval 7, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re) :
    ∀ x ∈ e.interval 6, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re := by
  classical
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have haend : e.m₁ ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂] := by simp
  obtain ⟨ha0,ha1,ham⟩ := simple_end_away_marks e e.m₁ haend
  choose L hroot hL using fun k => upper_root_end_limit h e.m₁ ha0 ha1 ham (r k) (hra k).continuousOn (hrq k)
  have h60 : ∀ x ∈ e.interval 6, x ≠ 0 := by
    intro x hx; change 1<x ∧ x<e.m₁ at hx; linarith [hx.1]
  have h6ca : ∀ x ∈ e.interval 6, x ≠ d.ca := fun x hx => four_root_interval_away_node h 6 hx (by decide)
  have h70 : ∀ x ∈ e.interval 7, x ≠ 0 := by
    intro x hx; change e.m₁<x ∧ x<e.m₂ at hx; linarith [hx.1]
  have ha6 : e.m₁ ∈ closure (e.interval 6) := by
    change e.m₁ ∈ closure (Ioo 1 e.m₁); rw [closure_Ioo ho6.ne]; exact ⟨ho6.le,le_rfl⟩
  have ha7 : e.m₁ ∈ closure (e.interval 7) := by
    change e.m₁ ∈ closure (Ioo e.m₁ e.m₂); rw [closure_Ioo ho7.ne]; exact ⟨le_rfl,ho7.le⟩
  haveI : NeBot (𝓝[e.interval 6] e.m₁) := mem_closure_iff_nhdsWithin_neBot.mp ha6
  have hB (k : Fin 4) : Tendsto (boundaryValue (r k)) (𝓝[e.interval 6] e.m₁) (𝓝 (L k)) := by
    have ht := boundary_profile_limit (A := fun _ => 1) (S := e.interval 6)
      (by simpa only [one_mul] using hL k)
      (fun x hx => exists_upper_boundary_germ h 6 hx (h60 x hx) (r k) (hra k) (hrq k))
      (fun _ _ => continuousAt_const)
    simpa only [one_mul] using ht
  have hreal (k : Fin 4) : (L k).im=0 := by
    apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (hB k))
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (boundary_all_real_of_count_four_core h r hra hrq hri 6 hx (h60 x hx) (h6ca x hx) (by decide) k).symm
  have hconj : star (L 0)=L 2 := by
    apply conjugate_profile_limits (A := fun _ => 1) ha7
      (by simpa only [one_mul] using hL 0) (by simpa only [one_mul] using hL 2)
      (fun x hx => exists_upper_boundary_germ h 7 hx (h70 x hx) (r 0) (hra 0) (hrq 0))
      (fun x hx => exists_upper_boundary_germ h 7 hx (h70 x hx) (r 2) (hra 2) (hrq 2))
      (fun _ _ => continuousAt_const) (by intro x hx; simp)
    intro x hx
    have hh := boundary_outer_interval_swap_core h hra hrq hri hinfty 7 (Or.inr rfl) hx 0
    change star (boundaryValue (r 0) x)=boundaryValue (r (Equiv.swap 0 2 0)) x at hh
    simpa only [Equiv.swap_apply_left] using hh
  have he : L 0=L 2 := by
    have hh : star (L 0)=L 0 := by apply Complex.ext <;> simp [Complex.star_def,hreal 0]
    exact hh.symm.trans hconj
  let π : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let R : Fin 4 → ℂ → ℂ := fun k => r (π k)
  let V : Fin 4 → ℂ := fun k => L (π k)
  have hRq : ∀ k z, 0 < z.im → d.G (R k z) z=0 := fun k => hrq (π k)
  have hRi : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => R k z) :=
    fun z hz hw => (hri z hz hw).comp π.injective
  have hf := quartic_limit_factorization h e.m₁ R hRq hRi V (fun k => hL (π k))
  have heV : V 0=V 1 := by simpa [V,π,Equiv.swap_apply_def] using he
  have hs3 : d.Gy (L 3) e.m₁ ≠ 0 := by
    simpa [V,π,Equiv.swap_apply_def] using simple_end_remaining_limits_simple h e.m₁ haend V (fun k => hroot (π k)) hf heV 3 (by decide) (by decide)
  have hs1 : d.Gy (L 1) e.m₁ ≠ 0 := by
    simpa [V,π,Equiv.swap_apply_def] using simple_end_remaining_limits_simple h e.m₁ haend V (fun k => hroot (π k)) hf heV 2 (by decide) (by decide)
  have hlt := oneMatching_ordered_simple_limits h 7 (Subset.refl _) h70 ha7 r hra hrq hri (hL 3) (hL 1)
    (hroot 3) hs3 (hreal 3) (hreal 1) ho
  exact boundary_order_from_simple_limits h 6 isPreconnected_Ioo (Subset.refl _) h60 h6ca ha6 r hra hrq hri 3 1
    (hL 3) (hL 1) (hroot 3) (hroot 1) hs3 hs1 (hreal 3) (hreal 1) hlt

#print axioms oneMatching_beta_order_through_m1
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked