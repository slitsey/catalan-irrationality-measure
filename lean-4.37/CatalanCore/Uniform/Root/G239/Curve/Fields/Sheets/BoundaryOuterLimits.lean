module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryOuterOrder
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.ExtremeMultiplicity
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.EndpointGerms

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Bornology Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_outer_endpoint_limits_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hra : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (y k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z))
    (hinfty : ∀ k, Tendsto (fun z : ℂ => z*y k z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ)))
    (I : Fin 9) (a : ℝ) (hIa : (I=0 ∧ a=e.uL) ∨ (I=8 ∧ a=e.m₂)) :
    ∃ L : Fin 4 → ℂ, (∀ k, d.G (L k) a=0 ∧ (L k).im=0 ∧
      Tendsto (y k) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (L k))) ∧
      (∀ k, k=1 ∨ k=3 → d.Gy (L k) a ≠ 0) := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have hI : I=0 ∨ I=8 := hIa.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have haend : a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂] := by
    rcases hIa with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp
  obtain ⟨ha0,ha1,ham⟩ := simple_end_away_marks e a haend
  choose L hroot hL using fun k => upper_root_end_limit h a ha0 ha1 ham (y k)
    (hra k).continuousOn (hrq k)
  have hf := quartic_limit_factorization h a y hrq hri L hL
  haveI : NeBot (𝓝[e.interval I] a) := by
    rcases hIa with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change NeBot (𝓝[<] e.uL); infer_instance
    · change NeBot (𝓝[>] e.m₂); infer_instance
  have hx0 : ∀ x ∈ e.interval I, x ≠ 0 := by
    intro x hx
    rcases hI with rfl|rfl
    · change x<e.uL at hx; linarith
    · change e.m₂<x at hx; linarith
  have hxnode : ∀ x ∈ e.interval I, x ≠ d.ca := by
    intro x hx
    apply four_root_interval_away_node h I hx
    rcases hI with rfl|rfl <;> decide
  have hB (k : Fin 4) : Tendsto (boundaryValue (y k)) (𝓝[e.interval I] a) (𝓝 (L k)) := by
    have ht := boundary_profile_limit (A := fun _ => 1) (S := e.interval I)
      (by simpa only [one_mul] using hL k)
      (fun x hx => exists_upper_boundary_germ h I hx (hx0 x hx) (y k) (hra k) (hrq k))
      (fun _ _ => continuousAt_const)
    simpa only [one_mul] using ht
  have hreal (k : Fin 4) : (L k).im=0 := by
    apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (hB k))
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hfcount : (![4,2,4,2,0,2,4,2,4] : Fin 9 → ℕ) I=4 := by
      rcases hI with rfl|rfl <;> decide
    have he := boundary_all_real_star_core h y hra hrq hri I hx (hx0 x hx) (hxnode x hx) hfcount k
    have him := congrArg Complex.im he
    simp only [Complex.star_def,Complex.conj_im] at him
    change 0=(boundaryValue (y k) x).im
    linarith
  let v : ℝ := if I=0 then 1 else -1
  have hv : v ≠ 0 := by dsimp [v]; split_ifs <;> norm_num
  obtain ⟨b,hb,hby,hbound⟩ : ∃ b : ℝ, d.G b a=0 ∧ d.Gy b a=0 ∧
      ∀ r : ℝ, d.G r a=0 → v*b ≤ v*r := by
    rcases hIa with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨b,hb,hby,hbound⟩ := h.rank_uL
      exact ⟨b,hb,hby,by simpa [v] using hbound⟩
    · obtain ⟨b,hb,hby,hbound⟩ := h.rank_m₂
      refine ⟨b,hb,hby,?_⟩
      intro r hr
      have hh := hbound r hr
      simpa [v] using neg_le_neg hh
  have hmin (k : Fin 4) : v*(b : ℂ).re ≤ v*(L k).re := by
    have he : ((L k).re : ℂ)=L k := by apply Complex.ext <;> simp [hreal k]
    exact hbound (L k).re (by rw [he]; exact hroot k)
  have hT (k : Fin 4) : Tendsto (fun x : ℝ => v*(boundaryValue (y k) x).re)
      (𝓝[e.interval I] a) (𝓝 (v*(L k).re)) :=
    tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp (hB k))
  refine ⟨L,fun k => ⟨hroot k,hreal k,hL k⟩,?_⟩
  intro k hk
  have h20 : v*(L 2).re ≤ v*(L 0).re := by
    apply le_of_tendsto_of_tendsto (hT 2) (hT 0)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (boundary_outer_signed_order_core h hra hrq hri hinfty I hI k hk hx).1
  have h0k : v*(L 0).re ≤ v*(L k).re := by
    apply le_of_tendsto_of_tendsto (hT 0) (hT k)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (boundary_outer_signed_order_core h hra hrq hri hinfty I hI k hk hx).2
  have hne : L k ≠ (b : ℂ) := extreme_remaining_factors_ne _ _ (b : ℂ) L hf
    (simple_end_second_nonzero_at_double h a haend b hb hby)
    (fun i => by simpa only [Complex.ofReal_im] using hreal i) v hv hmin h20 k
    (by rcases hk with rfl|rfl <;> decide) (by rcases hk with rfl|rfl <;> decide) h0k
  exact simple_end_other_roots_simple h a haend b hb hby hne (hroot k)

theorem boundary_outer_endpoint_limits {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    (I : Fin 9) (a : ℝ) (hIa : (I=0 ∧ a=e.uL) ∨ (I=8 ∧ a=e.m₂)) :
    ∃ L : Fin 4 → ℂ, (∀ k, d.G (L k) a=0 ∧ (L k).im=0 ∧
      Tendsto (y k) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (L k))) ∧
      (∀ k, k=1 ∨ k=3 → d.Gy (L k) a ≠ 0) :=
  boundary_outer_endpoint_limits_core h hy.analytic hy.quartic hy.injective hy.mark_infty I a hIa

#print axioms boundary_outer_endpoint_limits

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
