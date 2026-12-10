module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.OpeningPhase
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelTransitions

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric

theorem bandOpening_collar {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (k : Fin 6) (hk : k ≠ 1) {x : ℝ}
    (hx : x ∈ C.interval (bandInterval k)) :
    ∃ r > (0 : ℝ), ball (x : ℂ) r ∩ {z : ℂ | 0 < z.im} ⊆ bandOpening D k := by
  fin_cases k <;> dsimp [bandOpening,bandInterval] at hx ⊢
  · exact hD.rowLeft_collar x hx
  · exact False.elim (hk rfl)
  · exact hD.column_collar x hx
  · exact hD.column_collar x hx
  · exact hD.rowRight_collar x hx
  · exact hD.rowRight_collar x hx

theorem collar_excludes_closure {U : Set ℂ} {x : ℝ} {r : ℝ} (hr : 0 < r)
    (hcollar : ball (x : ℂ) r ∩ {z : ℂ | 0 < z.im} ⊆ U) :
    (x : ℂ) ∉ closure ({z : ℂ | 0 < z.im} \ U) := by
  intro hx
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp hx r hr
  have hzball : z ∈ ball (x : ℂ) r := by simpa only [mem_ball,dist_comm] using hd
  exact hz.2 (hcollar ⟨hzball,hz.1⟩)

theorem bandOpening_real_trace {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (k : Fin 6) (hk : k ≠ 1) (x : ℝ) :
    (x : ℂ) ∈ closure (bandOpening D k) ↔ x ∈ closure (C.interval (bandInterval k)) := by
  fin_cases k
  all_goals first
    | exact False.elim (hk rfl)
    | simpa [bandOpening,bandInterval,Seams.interval_closure] using hD.rowLeft_trace x
    | simpa [bandOpening,bandInterval,Seams.interval_closure] using hD.column_trace x
    | simpa [bandOpening,bandInterval,Seams.interval_closure] using hD.rowRight_trace x

theorem gap_not_band_closure {P : Parameters} (C : Curve P) (k : Fin 6) {x : ℝ}
    (hx : x ∈ C.interval (gapInterval k)) : x ∉ closure (C.interval (bandInterval k)) := by
  intro h
  rw [Seams.interval_closure] at h
  fin_cases k <;> norm_num [gapInterval,bandInterval,Ends.interval] at hx h <;> linarith

theorem PhaseDisc.real_interval {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : PhaseDisc E) {x : ℝ}
    (hx : (x : ℂ) ∈ ball (endpointCentre C k : ℂ) B.radius) (hm : (x : ℂ) ∉ marked C) :
    x ∈ C.interval (bandInterval k) ∨ x ∈ C.interval (gapInterval k) := by
  obtain ⟨I,hI⟩ := LimitZero.exists_interval_of_not_mem_endSet C.toEnds x
    (fun h => hm (endSet_subset_marked C h))
  have hi := (B.point (x : ℂ) hx).adjacent I (by simpa only [Complex.ofReal_re] using hI)
  rcases hi with rfl|rfl
  · exact Or.inl hI
  · exact Or.inr hI

theorem PhaseDisc.plain_angle {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : PhaseDisc E) {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (hk : k ≠ 1) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) B.radius) (hm : z ∉ marked C)
    (hu : 0 ≤ z.im) (ho : z ∈ closure ({w : ℂ | 0 < w.im} \ bandOpening D k)) :
    |(E.f z).arg| < Real.pi := by
  apply abs_lt.mpr
  refine ⟨Complex.neg_pi_lt_arg _,Complex.arg_lt_pi_iff.mpr ?_⟩
  by_cases him : z.im = 0
  · have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him]
    have hzR : (z.re : ℂ) ∈ ball (endpointCentre C k : ℂ) B.radius := he.symm ▸ hz
    have hmR : (z.re : ℂ) ∉ marked C := he.symm ▸ hm
    rcases B.real_interval hzR hmR with hb|hg
    · obtain ⟨r,hr,hcollar⟩ := bandOpening_collar hD k hk hb
      exact False.elim (collar_excludes_closure hr hcollar (he.symm ▸ ho))
    · have hh := (B.point z hz).real_axes.2.2 hg
      rw [he] at hh
      exact Or.inl hh.le
  · have hh := (B.point z hz).f_side (lt_of_le_of_ne hu (Ne.symm him))
    cases hr : bandRight k <;> simp only [hr,ite_true,ite_false] at hh
    · exact Or.inr (ne_of_gt hh)
    · exact Or.inr (ne_of_lt hh)

theorem PhaseDisc.opening_real_angle {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : PhaseDisc E) {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (hk : k ≠ 1) {x : ℝ}
    (hx : (x : ℂ) ∈ ball (endpointCentre C k : ℂ) B.radius) (hm : (x : ℂ) ∉ marked C)
    (ho : (x : ℂ) ∈ closure (bandOpening D k)) :
    Real.pi/3 < |(E.f x).arg| := by
  have htrace := (bandOpening_real_trace hD k hk x).mp ho
  rcases B.real_interval hx hm with hb|hg
  · have hh := (B.point (x : ℂ) hx).real_axes
    simp only [Complex.ofReal_re] at hh
    rw [Complex.arg_eq_pi_iff.mpr ⟨hh.2.1 hb,hh.1⟩,abs_of_pos Real.pi_pos]
    linarith [Real.pi_pos]
  · exact False.elim (gap_not_band_closure C k hg htrace)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
