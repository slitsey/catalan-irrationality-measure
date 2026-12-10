module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CbComplement
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.OpeningTrace

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric

theorem EndDisc.cb_sector_margins {P : Parameters} {C : Curve P} {E : EndpointPhases C 1}
    (B : EndDisc E) (hP : Admissible P) {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) :
    ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ K : Set ℂ, IsCompact K →
      K ⊆ ball (C.cb : ℂ) r \ marked C →
      ∃ θ ∈ Ioo (0 : ℝ) (Real.pi/2),
        (∀ z ∈ K, 0 < z.im → z ∈ D.left → |(E.f z).arg| ≤ Real.pi-θ) ∧
        (∀ z ∈ K, 0 < z.im → z ∉ D.left → Real.pi/3+θ ≤ |(E.f z).arg|) := by
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp (B.cb_complement_negative hP hD)
  let r := min B.radius s
  have hr : 0 < r := lt_min B.radius_pos hs
  have hrB : r ≤ B.radius := min_le_left _ _
  have hrs : r ≤ s := min_le_right _ _
  obtain ⟨xL,hxL,htrace,_,hclosed⟩ := hD.left_trace
  have hout : closure ({z : ℂ | 0 < z.im} \ D.left) ⊆ D.leftᶜ :=
    closure_minimal (fun _ hz => hz.2) hD.open_left.isClosed_compl
  refine ⟨r,hr,hrB,?_⟩
  intro K hK hKU
  let A := K ∩ {z : ℂ | 0 ≤ z.im} ∩ closure D.left
  let L := K ∩ {z : ℂ | 0 ≤ z.im} ∩ closure ({z : ℂ | 0 < z.im} \ D.left)
  have hc : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hA : IsCompact A := (hK.inter_right hc).inter_right isClosed_closure
  have hL : IsCompact L := (hK.inter_right hc).inter_right isClosed_closure
  have hf : ContinuousOn E.f K := fun z hz =>
    (B.phases z (ball_subset_ball hrB (hKU hz).1)).f_analytic.continuousAt.continuousWithinAt
  have hf0 : ∀ z ∈ K, E.f z ≠ 0 := by
    intro z hz
    apply (B.phases z (ball_subset_ball hrB (hKU hz).1)).f_nonzero
    intro he
    apply (hKU hz).2
    rw [he]
    simp [endpointCentre,marked]
  have hplain : ∀ z ∈ A, |(E.f z).arg| < Real.pi := by
    intro z hz
    have hzB := ball_subset_ball hrB (hKU hz.1.1).1
    apply abs_lt.mpr
    refine ⟨Complex.neg_pi_lt_arg _,Complex.arg_lt_pi_iff.mpr ?_⟩
    by_cases him : z.im = 0
    · have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him]
      rcases B.phaseDisc.real_interval (he.symm ▸ hzB) (he.symm ▸ (hKU hz.1.1).2) with hb|hg
      · have hb' : C.cb < z.re := hb.1
        have hcl := (hclosed z.re).mp (he.symm ▸ hz.2)
        exact False.elim (not_lt_of_ge hcl.2 hb')
      · have hh := (B.phases z hzB).real_axes.2.2 hg
        rw [he] at hh
        exact Or.inl hh.le
    · exact Or.inr (B.phaseDisc.image_nonreal hzB him)
  have hlens : ∀ z ∈ L, Real.pi/3 < |(E.f z).arg| := by
    intro z hz
    have hzB := ball_subset_ball hrB (hKU hz.1.1).1
    by_cases him : z.im = 0
    · have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him]
      rcases B.phaseDisc.real_interval (he.symm ▸ hzB) (he.symm ▸ (hKU hz.1.1).2) with hb|hg
      · have hh := (B.phases z hzB).real_axes
        have hneg : (E.f z).re < 0 := by simpa only [he] using hh.2.1 hb
        have himf : (E.f z).im = 0 := by simpa only [he] using hh.1
        rw [Complex.arg_eq_pi_iff.mpr ⟨hneg,himf⟩,abs_of_pos Real.pi_pos]
        linarith [Real.pi_pos]
      · have hg' : -1 < z.re ∧ z.re < C.cb := hg
        have hzU : (z.re : ℂ) ∈ D.left := (htrace z.re).mpr
          ⟨by linarith [hxL,C.order.1,hg'.1],hg'.2⟩
        exact False.elim ((hout hz.2) (he ▸ hzU))
    · exact phase_negative_angle (hsub (ball_subset_ball hrs (hKU hz.1.1).1)
        (lt_of_le_of_ne hz.1.2 (Ne.symm him)) (hout hz.2))
  obtain ⟨θ,hθ,hθA,hθL⟩ := compact_angle_margins hA hL
    (hf.mono (fun _ hz => hz.1.1)) (hf.mono (fun _ hz => hz.1.1))
    (fun z hz => hf0 z hz.1.1) (fun z hz => hf0 z hz.1.1) hplain hlens
  refine ⟨θ,hθ,?_,?_⟩
  · intro z hz him ho
    exact hθA z ⟨⟨hz,him.le⟩,subset_closure ho⟩
  · intro z hz him ho
    exact hθL z ⟨⟨hz,him.le⟩,subset_closure ⟨him,ho⟩⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
