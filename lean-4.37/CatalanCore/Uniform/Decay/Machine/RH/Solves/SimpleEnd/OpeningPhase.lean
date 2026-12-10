module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.BandReference
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.BandPhase
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PhaseAngle

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric

def bandAnchor {P : Parameters} (C : Curve P) : Fin 6 → ℝ :=
  ![C.uL,C.cb,C.s₁,C.s₁,C.m₁,C.m₁]

def bandOpening (D : Lenses) : Fin 6 → Set ℂ :=
  ![D.rowLeft,D.left,D.column,D.column,D.rowRight,D.rowRight]

theorem band_reference_at_end {P : Parameters} (hP : Admissible P) (C : Curve P) (k : Fin 6) :
    ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ), 0 < z.im →
      bandPhase C (activeSecond k) (activeFirst k) (bandAnchor C k) z =
        bandPhase C (activeSecond k) (activeFirst k) (endpointCentre C k) z := by
  fin_cases k
  all_goals first
    | exact Eventually.of_forall (fun _ _ => rfl)
    | exact column_band_reference C
    | exact row_band_reference hP C

theorem opening_bandPhase_positive {P : Parameters} {C : Curve P} {δ : ℝ}
    {D : Lenses} (hD : D.Adapted C δ) (k : Fin 6) (hk : k ≠ 1) {z : ℂ}
    (hz : z ∈ closure (bandOpening D k)) (him : 0 < z.im) :
    0 < bandPhase C (activeSecond k) (activeFirst k) (bandAnchor C k) z := by
  fin_cases k
  all_goals simp only [bandOpening,activeSecond,activeFirst,bandAnchor,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Matrix.head_cons] at hz ⊢
  · exact hD.rowLeft_positive z hz him
  · exact False.elim (hk rfl)
  · exact hD.column_positive z hz him
  · exact hD.column_positive z hz him
  · exact hD.rowRight_positive z hz him
  · exact hD.rowRight_positive z hz him

theorem EndDisc.opening_phase_negative {P : Parameters} {C : Curve P} {k : Fin 6}
    (hP : Admissible P) {E : EndpointPhases C k} (B : EndDisc E)
    {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) (hk : k ≠ 1) :
    ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ),
      z ∈ ball (endpointCentre C k : ℂ) B.radius →
      z ∈ closure (bandOpening D k) → 0 < z.im → (AiryProof.phase (E.f z)).re < 0 := by
  filter_upwards [band_reference_at_end hP C k] with z hzref hzB hzD him
  rw [B.airy_real_band_phase hzB him,← hzref him]
  have hp : 0 < (P.n0 : ℝ) := Nat.cast_pos.mpr hP.1
  exact mul_neg_of_neg_of_pos (by linarith) (opening_bandPhase_positive hD k hk hzD him)

theorem EndDisc.opening_angle {P : Parameters} {C : Curve P} {k : Fin 6}
    (hP : Admissible P) {E : EndpointPhases C k} (B : EndDisc E)
    {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) (hk : k ≠ 1) :
    ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ),
      z ∈ ball (endpointCentre C k : ℂ) B.radius →
      z ∈ closure (bandOpening D k) → 0 < z.im → Real.pi/3 < |(E.f z).arg| := by
  filter_upwards [B.opening_phase_negative hP hD hk] with z hz hzB hzD him
  exact phase_negative_angle (hz hzB hzD him)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

