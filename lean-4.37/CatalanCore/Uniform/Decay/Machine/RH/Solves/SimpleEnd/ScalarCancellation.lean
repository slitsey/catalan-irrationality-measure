module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.NominalInitial
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.NominalDerivative

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set CatalanMeasure.Parametric

theorem EndpointPhases.nominal_cancellation {P : Parameters} (hP : Admissible P) {C : Curve P}
    {k : Fin 6} (E : EndpointPhases C k) (j : ℕ) :
    ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ), 0 < z.im →
      Complex.exp (((P.n0*j : ℝ) : ℂ)*E.A z) = nominalCharacter C k j*nominalScalar P k j z := by
  obtain ⟨hR,hR0⟩ := nominalScalar_germ C k j
  apply exp_upper_germ_of_logderivative E.A_germ hR hR0 (E.nominal_initial hP j)
  filter_upwards [E.A_hasDerivAt] with z hz him
  exact ⟨hz him,nominalScalar_hasDerivAt hP k j him⟩

theorem EndDisc.nominal_cancellation {P : Parameters} (hP : Admissible P) {C : Curve P}
    {k : Fin 6} {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (endpointCentre C k : ℂ) B.radius) (him : 0 < z.im) :
    Complex.exp (((P.n0*j : ℝ) : ℂ)*E.A z) = nominalCharacter C k j*nominalScalar P k j z := by
  obtain ⟨hR,hR0⟩ := nominalScalar_germ C k j
  apply exp_upper_ball_of_logderivative
    (a := fun w => correction P Beta.sq (activeFirst k) w-correction P Beta.sq (activeSecond k) w) B.radius_pos E.A_germ hR hR0 (E.nominal_initial hP j) ?_ z ⟨hz,him⟩
  intro w hw
  have hp := B.phases w hw.1
  exact ⟨curve_correction_hasDerivAt C _ _ hw.2 (hp.phase_derivative hw.2),
    nominalScalar_hasDerivAt hP k j hw.2,nominalScalar_ne_zero P k j hp.singular_ne.2.1 hp.singular_ne.2.2⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
