module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.PhaseGrowth.Power
public import CatalanCore.Uniform.Decay.Machine.CauchyRep
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Set Filter Topology

/-- Continuity off the finite system fills the real points in a nonreal end bound. -/
 theorem endGrowth_of_nonreal_bound {ι : Type} [Fintype ι] (S : LegSystem ι)
    {G : ℂ → ℂ} (hG : ContinuousOn G S.suppᶜ) (a : ℂ) {C r : ℝ}
    (hC : 0≤C) (hr : 0<r)
    (hb : ∀ z, z ∉ S.supp → z.im≠0 → 0<‖z-a‖ → ‖z-a‖<r →
      ‖G z‖≤C*‖z-a‖^(-1/2:ℝ)) : EndGrowth S G a := by
  refine ⟨C,1/2,r,hC,by norm_num,hr,?_⟩
  intro z hz hd0 hdr
  rw [show -(1/2:ℝ)=(-1/2:ℝ) from by norm_num]
  by_cases hi : z.im≠0
  · exact hb z hz hi hd0 hdr
  have hzi : z.im=0 := not_ne_iff.mp hi
  let f : ℝ → ℂ := fun t => z+(t:ℂ)*I
  have hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 z) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f] using (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hGc : ContinuousAt G z := hG.continuousAt (S.isCompact_supp.isClosed.isOpen_compl.mem_nhds hz)
  have hR : ContinuousAt (fun v : ℂ => C*‖v-a‖^(-1/2:ℝ)) z := by
    have hn : ContinuousAt (fun v : ℂ => ‖v-a‖) z := by fun_prop
    exact continuousAt_const.fun_mul (hn.rpow_const (Or.inl hd0.ne'))
  have hLlim := (hGc.norm.tendsto).comp hf
  have hRlim := hR.tendsto.comp hf
  apply le_of_tendsto_of_tendsto hLlim hRlim
  have hdist : ∀ᶠ v in 𝓝 z, 0<‖v-a‖ ∧ ‖v-a‖<r := by
    exact (show Continuous (fun v : ℂ => ‖v-a‖) by fun_prop).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds ⟨hd0,hdr⟩)
  filter_upwards [hf.eventually (S.isCompact_supp.isClosed.isOpen_compl.mem_nhds hz),
    hf.eventually hdist,self_mem_nhdsWithin] with t ht htd ht0
  have him : (f t).im=t := by simp [f,hzi]
  exact hb (f t) ht (by rw [him]; exact (show 0<t from ht0).ne') htd.1 htd.2

/-- The physical branch and its reflection meet every finite EndGrowth condition.
The branch input is only the explicit projection identity and its pointwise norm formula. -/
 theorem endGrowth_of_phase_branches {ι : Type} [Fintype ι] (S : LegSystem ι)
    {G : ℂ → ℂ} (hG : ContinuousOn G S.suppᶜ)
    (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0<η) {c : ℝ} (hc : 0≤c)
    (hbranch : ∀ z, z ∉ S.supp → z.im≠0 →
      ∃ w ∈ CoverAux.upper,
        (CoverAux.projection ξ η w=z ∨ CoverAux.projection ξ η w=star z) ∧
          ‖G z‖≤c+‖phase ξ η charges w‖) (a : ℂ) : EndGrowth S G a := by
  obtain ⟨C1,r1,hC1,hr1,h1⟩ := phase_half_power_growth ξ η charges hη a
  obtain ⟨C2,r2,hC2,hr2,h2⟩ := phase_half_power_growth ξ η charges hη (star a)
  let C := max C1 C2
  let r := min 1 (min r1 r2)
  have hC : 0≤C := le_trans hC1 (le_max_left _ _)
  have hr : 0<r := lt_min (by norm_num) (lt_min hr1 hr2)
  apply endGrowth_of_nonreal_bound S hG a (C := c+C) (r := r) (add_nonneg hc hC) hr
  intro z hz hzi hd0 hdr
  obtain ⟨w,hw,he,hGbound⟩ := hbranch z hz hzi
  have hph : ‖phase ξ η charges w‖≤C*‖z-a‖^(-1/2:ℝ) := by
    rcases he with he|he
    · have h := h1 w hw (by rw [he]; exact hd0) (by rw [he]; exact lt_of_lt_of_le hdr (le_trans (min_le_right _ _) (min_le_left _ _)))
      rw [he] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd0.le _))
    · have hn : ‖CoverAux.projection ξ η w-star a‖=‖z-a‖ := by
        rw [he,←star_sub,norm_star]
      have h := h2 w hw (by rw [hn]; exact hd0)
        (by rw [hn]; exact lt_of_lt_of_le hdr (le_trans (min_le_right _ _) (min_le_right _ _)))
      rw [hn] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd0.le _))
  have hp : 1≤‖z-a‖^(-1/2:ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd0
      (le_trans hdr.le (min_le_left _ _)) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hp hc]

#print axioms endGrowth_of_phase_branches
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace




