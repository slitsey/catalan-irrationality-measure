module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.OpeningTrace

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric

theorem EndDisc.opening_sector_margins {P : Parameters} {C : Curve P} {k : Fin 6}
    (hP : Admissible P) {E : EndpointPhases C k} (B : EndDisc E)
    {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) (hk : k ≠ 1) :
    ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ K : Set ℂ, IsCompact K →
      K ⊆ ball (endpointCentre C k : ℂ) r \ marked C →
      ∃ θ ∈ Ioo (0 : ℝ) (Real.pi/2),
        (∀ z ∈ K, 0 < z.im → z ∉ bandOpening D k → |(E.f z).arg| ≤ Real.pi-θ) ∧
        (∀ z ∈ K, 0 < z.im → z ∈ bandOpening D k → Real.pi/3+θ ≤ |(E.f z).arg|) := by
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp (B.opening_angle hP hD hk)
  let r := min B.radius s
  have hr : 0 < r := lt_min B.radius_pos hs
  have hrB : r ≤ B.radius := min_le_left _ _
  have hrs : r ≤ s := min_le_right _ _
  refine ⟨r,hr,hrB,?_⟩
  intro K hK hKU
  let A := K ∩ {z : ℂ | 0 ≤ z.im} ∩ closure ({z : ℂ | 0 < z.im} \ bandOpening D k)
  let L := K ∩ {z : ℂ | 0 ≤ z.im} ∩ closure (bandOpening D k)
  have hclosed : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hA : IsCompact A := (hK.inter_right hclosed).inter_right isClosed_closure
  have hL : IsCompact L := (hK.inter_right hclosed).inter_right isClosed_closure
  have hf : ContinuousOn E.f K := fun z hz =>
    (B.phases z (ball_subset_ball hrB (hKU hz).1)).f_analytic.continuousAt.continuousWithinAt
  have heM : (endpointCentre C k : ℂ) ∈ marked C := by fin_cases k <;> simp [endpointCentre,marked]
  have hf0 : ∀ z ∈ K, E.f z ≠ 0 := by
    intro z hz
    apply (B.phases z (ball_subset_ball hrB (hKU hz).1)).f_nonzero
    intro he
    exact (hKU hz).2 (he.symm ▸ heM)
  have hplain : ∀ z ∈ A, |(E.f z).arg| < Real.pi := by
    intro z hz
    exact B.phaseDisc.plain_angle hD hk (ball_subset_ball hrB (hKU hz.1.1).1)
      (hKU hz.1.1).2 hz.1.2 hz.2
  have hlens : ∀ z ∈ L, Real.pi/3 < |(E.f z).arg| := by
    intro z hz
    have hzB := ball_subset_ball hrB (hKU hz.1.1).1
    by_cases him : z.im = 0
    · have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him]
      have hh := B.phaseDisc.opening_real_angle hD hk
        (he.symm ▸ hzB) (he.symm ▸ (hKU hz.1.1).2) (he.symm ▸ hz.2)
      exact (congrArg (fun w : ℂ => Real.pi/3 < |(E.f w).arg|) he).mp hh
    · exact hsub (ball_subset_ball hrs (hKU hz.1.1).1) hzB hz.2
        (lt_of_le_of_ne hz.1.2 (Ne.symm him))
  obtain ⟨θ,hθ,hθA,hθL⟩ := compact_angle_margins hA hL
    (hf.mono (fun _ hz => hz.1.1)) (hf.mono (fun _ hz => hz.1.1))
    (fun z hz => hf0 z hz.1.1) (fun z hz => hf0 z hz.1.1) hplain hlens
  refine ⟨θ,hθ,?_,?_⟩
  · intro z hz him ho
    exact hθA z ⟨⟨hz,him.le⟩,subset_closure ⟨him,ho⟩⟩
  · intro z hz him ho
    exact hθL z ⟨⟨hz,him.le⟩,subset_closure ho⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
