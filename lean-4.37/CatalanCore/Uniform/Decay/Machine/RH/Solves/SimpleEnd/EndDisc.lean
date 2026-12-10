module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PhaseDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ScalarDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ModelRows

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

structure EndDisc {P : Parameters} {C : Curve P} {k : Fin 6} (E : EndpointPhases C k) where
  radius : ℝ
  radius_pos : 0 < radius
  phases : ∀ z ∈ ball (endpointCentre C k : ℂ) radius, PhasePoint E z
  scalars : ∀ z ∈ ball (endpointCentre C k : ℂ) radius, ScalarPoint P k z

theorem end_disc_exists {P : Parameters} {C : Curve P} {k : Fin 6} (E : EndpointPhases C k) :
    Nonempty (EndDisc E) := by
  obtain ⟨D⟩ := phase_disc_exists E
  obtain ⟨S⟩ := scalar_disc_exists C k
  refine ⟨⟨min D.radius S.radius,lt_min D.radius_pos S.radius_pos,?_,?_⟩⟩
  · exact fun z hz => D.point z (ball_subset_ball (min_le_left _ _) hz)
  · exact fun z hz => S.point z (ball_subset_ball (min_le_right _ _) hz)

def EndDisc.phaseDisc {P : Parameters} {C : Curve P} {k : Fin 6} {E : EndpointPhases C k}
    (D : EndDisc E) : PhaseDisc E := ⟨D.radius,D.radius_pos,D.phases⟩

def EndDisc.shrink {P : Parameters} {C : Curve P} {k : Fin 6} {E : EndpointPhases C k}
    (D : EndDisc E) (r : ℝ) (hr : 0 < r) (hrs : r ≤ D.radius) : EndDisc E :=
  ⟨r,hr,fun z hz => D.phases z (ball_subset_ball hrs hz),
    fun z hz => D.scalars z (ball_subset_ball hrs hz)⟩

theorem EndDisc.model_unit {P : Parameters} {C : Curve P} {k : Fin 6} {E : EndpointPhases C k}
    (D : EndDisc E) {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) (o : Offset P) (parity : Fin 2)
    {z : ℂ} (hz : z ∈ ball (endpointCentre C k : ℂ) D.radius) (him : z.im ≠ 0) :
    IsUnit (physicalModel P k E.f κ t o parity z) := by
  have hκ0 : κ ≠ 0 := by intro h; simp [h] at hκ
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hzne : z ≠ (endpointCentre C k : ℂ) := by intro h; apply him; simp [h]
  exact modelAt_unit k hκ0 ((D.phases z hz).f_nonzero hzne)
    ((D.scalars z hz).actual_weight o parity ht0).2
    ((D.scalars z hz).offset_weight o 0).2 ((D.scalars z hz).offset_weight o 1).2

theorem EndDisc.model_holo {P : Parameters} {C : Curve P} {k : Fin 6} {E : EndpointPhases C k}
    (D : EndDisc E) (κ : ℂ) {t : ℂ} (ht : ‖t‖ = 1) (o : Offset P) (parity : Fin 2) :
    DifferentiableOn ℂ (physicalModel P k E.f κ t o parity)
      {z : ℂ | z ∈ ball (endpointCentre C k : ℂ) D.radius ∧ z.im ≠ 0} := by
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  intro z hz
  have hp := D.phases z hz.1
  have hs := D.scalars z hz.1
  exact (modelAt_analytic k κ hz.2 hp.f_analytic (hp.f_slit hz.2)
    (hs.actual_weight o parity ht0).1 (hs.offset_weight o 0).1 (hs.offset_weight o 1).1).differentiableAt.differentiableWithinAt

theorem EndDisc.model_gap_germ {P : Parameters} {C : Curve P} {k : Fin 6} {E : EndpointPhases C k}
    (D : EndDisc E) {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) (o : Offset P) (parity : Fin 2)
    {x : ℝ} (hx : (x : ℂ) ∈ ball (endpointCentre C k : ℂ) D.radius)
    (hI : x ∈ C.interval (gapInterval k)) :
    ∃ G : ℂ → Mat, AnalyticAt ℂ G x ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → physicalModel P k E.f κ t o parity z = G z) ∧
      (z.im < 0 → physicalModel P k E.f κ t o parity z *
        monomial (weights P o parity κ t) (gapInterval k) z = G z) := by
  have hκ0 : κ ≠ 0 := by intro h; simp [h] at hκ
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hp := D.phases (x : ℂ) hx
  have hs := D.scalars (x : ℂ) hx
  have hw := hs.actual_weight o parity ht0
  have h₀ := hs.offset_weight o 0
  have h₁ := hs.offset_weight o 1
  have hpos : 0 < (E.f x).re := hp.real_axes.2.2 hI
  obtain ⟨G,hG,he⟩ := modelAt_gap_germ k hκ0 hp.f_analytic hpos hw.1 h₀.1 h₁.1 hw.2 h₀.2 h₁.2
  refine ⟨G,hG,?_⟩
  filter_upwards [he] with z hz
  simpa only [physicalModel,physical_gap_placement P o parity κ t z k] using hz

theorem EndDisc.model_band_germ {P : Parameters} {C : Curve P} {k : Fin 6} {E : EndpointPhases C k}
    (D : EndDisc E) {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) (o : Offset P) (parity : Fin 2)
    {x : ℝ} (hx : (x : ℂ) ∈ ball (endpointCentre C k : ℂ) D.radius)
    (hI : x ∈ C.interval (bandInterval k)) :
    ∃ G : ℂ → Mat, AnalyticAt ℂ G x ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → physicalModel P k E.f κ t o parity z = G z) ∧
      (z.im < 0 → physicalModel P k E.f κ t o parity z *
        monomial (weights P o parity κ t) (bandInterval k) z = G z) := by
  have hκ0 : κ ≠ 0 := by intro h; simp [h] at hκ
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hp := D.phases (x : ℂ) hx
  have hs := D.scalars (x : ℂ) hx
  have hw := hs.actual_weight o parity ht0
  have h₀ := hs.offset_weight o 0
  have h₁ := hs.offset_weight o 1
  have hneg : (E.f x).re < 0 := hp.real_axes.2.1 hI
  have hup : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im →
      if bandRight k then (E.f z).im < 0 else 0 < (E.f z).im := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact (D.phases z hz).f_side
  have hlo : ∀ᶠ z in 𝓝 (x : ℂ), z.im < 0 →
      if bandRight k then 0 < (E.f z).im else (E.f z).im < 0 := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact D.phaseDisc.lower_side hz
  obtain ⟨G,hG,he⟩ := modelAt_band_germ k hκ0 hp.f_analytic hneg hw.1 h₀.1 h₁.1 hw.2 h₀.2 h₁.2 hup hlo
  refine ⟨G,hG,?_⟩
  filter_upwards [he] with z hz
  simpa only [physicalModel,placed_band_jump P o parity κ t z k] using hz

theorem EndDisc.model_jumps {P : Parameters} {C : Curve P} {k : Fin 6} {E : EndpointPhases C k}
    (D : EndDisc E) {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) (o : Offset P) (parity : Fin 2)
    (I : Fin 9) {x : ℝ} (hI : x ∈ C.interval I)
    (hx : (x : ℂ) ∈ ball (endpointCentre C k : ℂ) D.radius) (r a : Fin 4) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F x ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → physicalModel P k E.f κ t o parity z r a = F z) ∧
      (z.im < 0 → physicalModel P k E.f κ t o parity z r (Ends.sheet I a) * weights P o parity κ t I a z = F z) := by
  have hi := (D.phases (x : ℂ) hx).adjacent I hI
  rcases hi with he | he
  · subst I
    exact model_row_germs (fun _ => rfl) (D.model_band_germ hκ ht o parity hx hI) r a
  · subst I
    exact model_row_germs (fun _ => rfl) (D.model_gap_germ hκ ht o parity hx hI) r a

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
