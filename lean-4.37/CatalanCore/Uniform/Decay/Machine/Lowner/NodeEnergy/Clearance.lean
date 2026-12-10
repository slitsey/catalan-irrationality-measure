module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Contour
public import Mathlib.Topology.Order.Compact

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy
open Set
open CatalanCore.Uniform.Decay.Class

/-- Every fixed allowed contour has positive clearance from every bounded
nonnegative node interval. The compact beginning and vertical tail are both covered. -/
theorem allowed_contour_node_clearance (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (Γ : Contour) (hΓ : AllowedContour D pt Γ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η > (0:ℝ), ∀ s ∈ Γ.support, ∀ r ∈ Icc (0:ℝ) B, η ≤ ‖s.1-(r:ℂ)‖ := by
  obtain ⟨hx,hfar,γ,hLip,hzero,hpos,hcone,⟨T,hT,b,hb,htail⟩,rfl⟩ := hΓ
  have hcont : ContinuousOn γ (Icc 0 T) :=
    hLip.continuousOn.mono (fun t ht => ht.1)
  have hne (t r : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r) : γ t ≠ (r:ℂ) := by
    intro he
    by_cases ht0 : t=0
    · subst t
      rw [hzero] at he
      have hre := congrArg Complex.re he
      simp only [Complex.ofReal_re] at hre
      linarith
    · have hi := hpos t (lt_of_le_of_ne ht (Ne.symm ht0))
      rw [he] at hi
      simpa using hi
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc 0 B
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSn : S.Nonempty := ⟨(0,0),⟨⟨le_rfl,hT.le⟩,⟨le_rfl,hB⟩⟩⟩
  have hf : ContinuousOn (fun p : ℝ × ℝ => ‖γ p.1-(p.2:ℂ)‖) S := by
    apply ContinuousOn.norm
    apply ContinuousOn.sub
    · exact hcont.comp continuous_fst.continuousOn (fun p hp => hp.1)
    · exact Complex.continuous_ofReal.comp_continuousOn continuous_snd.continuousOn
  obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn hSn hf
  have hδ : 0 < ‖γ p.1-(p.2:ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne _ _ hp.1.1 hp.2.1))
  refine ⟨min ‖γ p.1-(p.2:ℂ)‖ b.im,lt_min hδ hb,?_⟩
  have hu (t : ℝ) (ht : 0 < t) (r : ℝ) (hr : r ∈ Icc (0:ℝ) B) :
      min ‖γ p.1-(p.2:ℂ)‖ b.im ≤ ‖γ t-(r:ℂ)‖ := by
    by_cases htT : t ≤ T
    · have hm := hmin (show (t,r) ∈ S from ⟨⟨ht.le,htT⟩,hr⟩)
      change ‖γ p.1-(p.2:ℂ)‖ ≤ ‖γ t-(r:ℂ)‖ at hm
      exact (min_le_left _ _).trans hm
    · have htT' : T ≤ t := (lt_of_not_ge htT).le
      rw [htail t htT']
      have hi : (b+((t-T:ℝ):ℂ)*Complex.I-(r:ℂ)).im = b.im+(t-T) := by simp
      have hn := Complex.im_le_norm (b+((t-T:ℝ):ℂ)*Complex.I-(r:ℂ))
      rw [hi] at hn
      exact (min_le_right _ _).trans (by linarith)
  rintro s ⟨q,hq,t,ht,rfl⟩ r hr
  simp only [reflectedContour,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact hu t ht r hr
  · have hn : ‖star (γ t)-(r:ℂ)‖ = ‖γ t-(r:ℂ)‖ := by
      simpa using (norm_star (γ t-(r:ℂ)))
    simpa only [ContourPath.site,hn] using hu t ht r hr

#print axioms allowed_contour_node_clearance
end CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy



