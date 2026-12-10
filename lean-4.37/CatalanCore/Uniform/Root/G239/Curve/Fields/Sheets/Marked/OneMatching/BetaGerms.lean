module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.InfinityGerm

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Metric Polynomial Bornology AlgebraicData CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem infinity_beta_pair_germs {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (hinfty : ∀ k, Tendsto (fun z : ℂ => z*r k z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-a1 P,-beta P,0,-beta P] : Fin 4 → ℝ) k : ℂ))) :
    ∃ F G : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ AnalyticAt ℂ G 0 ∧
      F 0= -(beta P : ℂ) ∧ G 0= -(beta P : ℂ) ∧ deriv F 0 ≠ deriv G 0 ∧
      ∀ᶠ u in 𝓝 (0 : ℂ), u.im < 0 →
        u⁻¹*r 1 u⁻¹=F u ∧ u⁻¹*r 3 u⁻¹=G u := by
  obtain ⟨f,hfa,hf0,hf1,hf2,hf3,hfd,hfr,hfi⟩ := infinity_node_sections h
  obtain ⟨i,hi⟩ := infinity_branch_matches_section (r 1) (hra 1) (hrq 1) f hfa hfr hfi
  obtain ⟨j,hj⟩ := infinity_branch_matches_section (r 3) (hra 3) (hrq 3) f hfa hfr hfi
  haveI : NeBot (𝓝[{u : ℂ | u.im < 0}] (0 : ℂ)) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [Complex.closure_setOfPred_im_lt]
    simp
  have hv (k l : Fin 4)
      (he : ∀ᶠ u in 𝓝 (0 : ℂ), u.im < 0 → u⁻¹*r k u⁻¹=f l u) :
      f l 0= ((![-a1 P,-beta P,0,-beta P] : Fin 4 → ℝ) k : ℂ) := by
    have he' : ∀ᶠ u in 𝓝[{u : ℂ | u.im < 0}] (0 : ℂ), u⁻¹*r k u⁻¹=f l u := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu huL
      exact hu huL
    exact tendsto_nhds_unique (((hfa l).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (Filter.EventuallyEq.symm he'))
      (infinity_normalized_limit (hinfty k))
  have hvi : f i 0= -(beta P : ℂ) := by simpa using hv 1 i hi
  have hvj : f j 0= -(beta P : ℂ) := by simpa using hv 3 j hj
  obtain ⟨ha,hab⟩ := infinity_residue_separation h
  have hb : 0 < beta P := lt_trans ha hab
  have hib (k : Fin 4) (hk : f k 0= -(beta P : ℂ)) : k=0 ∨ k=3 := by
    fin_cases k
    · exact Or.inl rfl
    · change f 1 0= -(beta P : ℂ) at hk
      rw [hf1] at hk
      have hh := congrArg Complex.re hk
      simp only [Complex.zero_re,Complex.neg_re,Complex.ofReal_re] at hh
      exfalso
      linarith
    · change f 2 0= -(beta P : ℂ) at hk
      rw [hf2] at hk
      have hh := congrArg Complex.re hk
      simp only [Complex.neg_re,Complex.ofReal_re] at hh
      exfalso
      linarith
    · exact Or.inr rfl
  have hij : i ≠ j := by
    intro he
    have heq : ∀ᶠ u in 𝓝[{u : ℂ | u.im < 0}] (0 : ℂ), u⁻¹*r 1 u⁻¹=u⁻¹*r 3 u⁻¹ := by
      filter_upwards [hi.filter_mono nhdsWithin_le_nhds,hj.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with u hu hv huL
      exact (hu huL).trans (he ▸ (hv huL).symm)
    have hw0 : d.w ≠ 0 := by intro hw; have hh := h.w_im; simpa [hw] using hh
    have hwinv : (0 : ℂ) ≠ d.w⁻¹ := (inv_ne_zero hw0).symm
    have hn : ∀ᶠ u in 𝓝[{u : ℂ | u.im < 0}] (0 : ℂ), u ≠ d.w⁻¹ :=
      (eventually_ne_nhds hwinv).filter_mono nhdsWithin_le_nhds
    obtain ⟨u,huEq,huW,huL⟩ := (heq.and (hn.and self_mem_nhdsWithin)).exists
    have hu0 : u ≠ 0 := by intro hz; simpa [hz] using huL
    have hui : u⁻¹ ≠ d.w := by
      intro hh
      apply huW
      simpa only [inv_inv] using congrArg Inv.inv hh
    have hh := hri u⁻¹ (inverse_im_pos huL) hui (mul_left_cancel₀ (inv_ne_zero hu0) huEq)
    norm_num at hh
  have hd : deriv (f i) 0 ≠ deriv (f j) 0 := by
    rcases hib i hvi with rfl|rfl <;> rcases hib j hvj with rfl|rfl
    · exact (hij rfl).elim
    · exact hfd
    · exact hfd.symm
    · exact (hij rfl).elim
  refine ⟨f i,f j,hfa i,hfa j,hvi,hvj,hd,?_⟩
  filter_upwards [hi,hj] with u hu hv
  exact fun huL => ⟨hu huL,hv huL⟩

#print axioms infinity_beta_pair_germs

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
