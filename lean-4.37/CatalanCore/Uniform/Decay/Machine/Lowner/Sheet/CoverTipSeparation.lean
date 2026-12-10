module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.TipSeparation
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
/-- The first quadrant misses the support in any regular lift coordinate at i.
Only the derivative -1 of the conjugated deck map is needed. -/
 theorem clock_quadrant_off_arc (L : AnalyticLeg) {ξ η : ℝ} (hη : η≠0)
    {W : ℂ → ℂ} (C : ClockedLift L ξ η W) (hv0 : C.v 0=I) (hvd : deriv C.v 0≠0) :
    ∃ δ>0, ∀ ζ : ℂ, ‖ζ‖<δ → 0≤ζ.re → 0<ζ.im → projection ξ η (C.v ζ) ∉ L.range := by
  have h0W : (0:ℂ) ∈ L.W := by simpa only [ofReal_zero] using L.Icc_subset 0 (by norm_num)
  have hva := C.v_hol.analyticOnNhd L.isOpen_W 0 h0W
  have hs := hva.hasStrictDerivAt
  let g := hs.localInverse C.v (deriv C.v 0) 0 hvd
  have hleft : ∀ᶠ ζ in 𝓝 (0:ℂ), g (C.v ζ)=ζ := hs.eventually_left_inverse hvd
  have hg0 : g I=0 := by simpa only [hv0] using Filter.EventuallyEq.eq_of_nhds hleft
  have hgd : HasDerivAt g (deriv C.v 0)⁻¹ I := by simpa only [hv0] using (hs.to_localInverse hvd).hasDerivAt
  have hdeck : HasDerivAt deck (-1) I := by
    change HasDerivAt (fun w : ℂ => -w⁻¹) (-1) I
    convert! (hasDerivAt_inv I_ne_zero).neg using 1 <;> simp [I_sq]
  let κ : ℂ → ℂ := fun ζ => g (deck (C.v ζ))
  have hκ0 : κ 0=0 := by simp only [κ,hv0,deck_I,hg0]
  have hdc : HasDerivAt (fun ζ => deck (C.v ζ)) (-1*deriv C.v 0) 0 := by
    simpa only [Function.comp_def] using
      (show HasDerivAt deck (-1) (C.v 0) by rw [hv0]; exact hdeck).comp 0 hva.differentiableAt.hasDerivAt
  have hκd : HasDerivAt κ (-1) 0 := by
    have hh := (show HasDerivAt g (deriv C.v 0)⁻¹ (deck (C.v 0)) by rw [hv0,deck_I]; exact hgd).comp 0 hdc
    convert hh using 1
    · rfl
    · field_simp
  have hfr : HasDerivAt (fun s : ℝ => -(κ (s:ℂ)).re) 1 0 := by
    convert! hκd.real_of_complex.neg using 1 <;> simp
  have hsign : ∀ᶠ s : ℝ in 𝓝 0, 0<s → (κ (s:ℂ)).re<0 := by
    have hh := real_sign_near_zero hfr (by norm_num) (by simp only [ofReal_zero,hκ0,zero_re,neg_zero])
    filter_upwards [hh] with s hs hsp
    exact neg_pos.mp (hs.1 hsp)
  obtain ⟨r,hr,hleftball⟩ := Metric.mem_nhds_iff.mp hleft
  obtain ⟨a,ha,hsignball⟩ := Metric.mem_nhds_iff.mp hsign
  let ε := min (min (r/2) (a/2)) (1/2:ℝ)
  have hε : 0<ε := lt_min (lt_min (half_pos hr) (half_pos ha)) (by norm_num)
  obtain ⟨ρ,hρ,hsep⟩ := closed_leg_separation L (show (0:ℝ) ∈ Icc 0 1 by norm_num) hε
  have hP : ContinuousAt (fun ζ => projection ξ η (C.v ζ)) 0 :=
    (differentiableAt_projection ξ η (show C.v 0 ∈ upper by rw [hv0]; exact I_mem_upper)).continuousAt.comp
      (f := C.v) (x := 0) hva.continuousAt
  have hP0 : projection ξ η (C.v 0)=L.γ 0 := C.project 0 h0W
  have hp : ∀ᶠ ζ in 𝓝 (0:ℂ), ‖projection ξ η (C.v ζ)-L.γ 0‖<ρ := by
    simpa only [mem_ball,dist_eq_norm,hP0] using hP.tendsto.eventually (ball_mem_nhds _ hρ)
  have hu : ∀ᶠ ζ in 𝓝 (0:ℂ), C.v ζ ∈ upper :=
    hva.continuousAt.preimage_mem_nhds (upper_open.mem_nhds (by rw [hv0]; exact I_mem_upper))
  have hb : ∀ᶠ ζ : ℂ in 𝓝 0, ζ ∈ ball (0:ℂ) r := ball_mem_nhds (0:ℂ) hr
  obtain ⟨δ,hδ,hgood⟩ := Metric.mem_nhds_iff.mp (hb.and (hp.and hu))
  refine ⟨δ,hδ,fun ζ hζ hre him hm => ?_⟩
  have hh := hgood (show ζ ∈ ball (0:ℂ) δ by simpa only [mem_ball,dist_zero_right] using hζ)
  have hzleft := hleftball hh.1
  obtain ⟨s,hs,hse⟩ := hm
  change L.γ (s:ℂ)=projection ξ η (C.v ζ) at hse
  have hsε : |s|<ε := by
    by_contra hn
    have hsρ := hsep s hs (by simpa only [sub_zero] using le_of_not_gt hn)
    simp only [ofReal_zero] at hsρ
    rw [hse] at hsρ
    exact not_lt_of_ge hsρ hh.2.1
  have hsr : |s|<r := lt_of_lt_of_le hsε ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith)))
  have hsa : |s|<a := lt_of_lt_of_le hsε ((min_le_left _ _).trans ((min_le_right _ _).trans (by linarith)))
  have hs1 : s<1 := by have h := hsε.trans_le (min_le_right _ _); linarith [le_abs_self s]
  have hsball : (s:ℂ) ∈ ball (0:ℂ) r := by simpa [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hsr
  have hvs : C.v (s:ℂ) ∈ upper := by
    rcases eq_or_lt_of_le hs.1 with he|he
    · subst s; simpa only [ofReal_zero,hv0] using I_mem_upper
    · exact C.v_upper s ⟨he,hs1⟩
  have hproj : projection ξ η (C.v ζ)=projection ξ η (C.v (s:ℂ)) :=
    hse.symm.trans (C.project _ (L.Icc_subset s hs)).symm
  rcases projection_fiber hη hh.2.2 hvs hproj with heq|heq
  · have he := congrArg g heq
    rw [hzleft,hleftball hsball] at he
    have hi := congrArg Complex.im he
    simp only [ofReal_im] at hi
    linarith
  · have he : ζ=κ (s:ℂ) := hzleft.symm.trans (congrArg g heq)
    by_cases hz : s=0
    · rw [hz,ofReal_zero,hκ0] at he
      simpa only [he,zero_im,lt_self_iff_false] using him
    have hsp : 0<s := lt_of_le_of_ne hs.1 (Ne.symm hz)
    have hneg := hsignball (show s ∈ ball (0:ℝ) a by simpa [mem_ball,Real.dist_eq,sub_zero] using hsa) hsp
    rw [he] at hre
    exact not_lt_of_ge hre hneg
#print axioms clock_quadrant_off_arc
end CatalanCore.Uniform.Decay.Machine.LownerSheet



