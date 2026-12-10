module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
@[expose] public section
set_option autoImplicit false
open Complex Set
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem segment_away_poles (e : ℝ) (he0 : e ≠ 0) (he1 : e ≠ 1) (z : ℂ) (hz : 0 < z.im) :
    ∃ η > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      η < ‖(e : ℂ)+(t : ℂ)*(z-e)‖ ∧ η < ‖(e : ℂ)+(t : ℂ)*(z-e)-1‖ := by
  let q : ℝ → ℂ := fun t => (e : ℂ)+(t : ℂ)*(z-e)
  have hq : Continuous q := by dsimp [q]; fun_prop
  have him (t : ℝ) : (q t).im = t*z.im := by simp [q]
  have hne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : q t ≠ 0 ∧ q t-1 ≠ 0 := by
    by_cases h0 : t = 0
    · subst t
      simp only [q,Complex.ofReal_zero,zero_mul,add_zero]
      exact ⟨by exact_mod_cast he0,sub_ne_zero.mpr (by exact_mod_cast he1)⟩
    · have hp : 0 < (q t).im := by rw [him]; exact mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h0)) hz
      constructor
      · intro hh; simp [hh] at hp
      · intro hh; have he := sub_eq_zero.mp hh; simp [he] at hp
  let f : ℝ → ℝ := fun t => min ‖q t‖ ‖q t-1‖
  have hf : Continuous f := hq.norm.min (hq.sub continuous_const).norm
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < f t := by
    intro t ht
    exact lt_min (norm_pos_iff.mpr (hne t ht).1) (norm_pos_iff.mpr (hne t ht).2)
  obtain ⟨d,hd,hb⟩ := isCompact_Icc.exists_forall_le' hf.continuousOn hpos
  refine ⟨d/2,half_pos hd,?_⟩
  intro t ht
  have hh := hb t ht
  have hlt : d/2 < f t := lt_of_lt_of_le (by linarith) hh
  exact ⟨lt_of_lt_of_le hlt (min_le_left _ _),lt_of_lt_of_le hlt (min_le_right _ _)⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

