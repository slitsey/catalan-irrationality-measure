module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.GrowthLocal
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric CoverAux

theorem compact_phase_log_bound (d : Data) {Θ : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hzero : ∀ w ∈ K, w ≠ 0)
    (hlocal : ∀ w₀ ∈ K, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝[upper] w₀,
      ‖Θ w‖ ≤ C*(1+|Real.log ‖d.z w-d.z w₀‖|)) (a : ℂ) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ w ∈ K, w ∈ upper → ‖d.z w-a‖ < r →
      ‖Θ w‖ ≤ C*(1+|Real.log ‖d.z w-a‖|) := by
  classical
  have hl : ∀ v : K, ∃ C r δ : ℝ, 0 ≤ C ∧ 0 < r ∧ 0 < δ ∧
      ∀ w : ℂ, dist w v.val < δ → w ∈ upper → ‖d.z w-a‖ < r →
        ‖Θ w‖ ≤ C*(1+|Real.log ‖d.z w-a‖|) := by
    intro v
    by_cases hv : d.z v.val = a
    · obtain ⟨C,hC,he⟩ := hlocal v.val v.property
      obtain ⟨δ,hδ,hsub⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
      refine ⟨C,1,δ,hC,by norm_num,hδ,?_⟩
      intro w hw hwu _
      simpa only [hv] using hsub hw hwu
    · have hz : ContinuousAt d.z v.val := by
        have hn := hzero v.val v.property
        change ContinuousAt (fun w : ℂ => (d.ξ : ℂ)+((d.η/2 : ℝ) : ℂ)*(w-w⁻¹)) v.val
        fun_prop (disch := assumption)
      have hp : 0 < ‖d.z v.val-a‖/2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv))
      have he : ∀ᶠ w in 𝓝 v.val, ‖d.z v.val-a‖/2 < ‖d.z w-a‖ :=
        (hz.fun_sub continuousAt_const).norm.eventually (Ioi_mem_nhds (by
          change ‖d.z v.val-a‖/2 < ‖d.z v.val-a‖
          linarith))
      obtain ⟨δ,hδ,hsub⟩ := Metric.eventually_nhds_iff.mp he
      exact ⟨0,‖d.z v.val-a‖/2,δ,le_rfl,hp,hδ,fun w hw _ hwa =>
        False.elim (not_lt_of_gt (hsub hw) hwa)⟩
  choose C r δ hC hr hδ hb using hl
  obtain ⟨t,ht⟩ := hK.elim_nhds_subcover' (fun v hv => ball v (δ ⟨v,hv⟩))
    (fun v hv => ball_mem_nhds v (hδ ⟨v,hv⟩))
  let rs : Finset ℝ := insert 1 (t.image r)
  let cs : Finset ℝ := insert 0 (t.image C)
  have hrs : rs.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hcs : cs.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let r₀ := rs.min' hrs
  let C₀ := cs.max' hcs
  have hr₀ : 0 < r₀ := by
    apply (Finset.lt_min'_iff rs hrs).mpr
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
      exact hr v
  have hC₀ : 0 ≤ C₀ := Finset.le_max' cs 0 (Finset.mem_insert_self _ _)
  refine ⟨C₀,r₀,hC₀,hr₀,?_⟩
  intro w hw hwu hwa
  obtain ⟨v,hv,hwv⟩ := mem_iUnion₂.mp (ht hw)
  have hrv : r₀ ≤ r v := Finset.min'_le rs _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r hv))
  have hcv : C v ≤ C₀ := Finset.le_max' cs _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem C hv))
  exact (hb v w (mem_ball.mp hwv) hwu (hwa.trans_le hrv)).trans
    (mul_le_mul_of_nonneg_right hcv (by positivity))

#print axioms compact_phase_log_bound

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
