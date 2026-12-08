module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Log

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy

open MeasureTheory Set
open CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy

noncomputable def logEnergy (μ : Measure ℂ) : ℝ := -energyC μ

/-- Here κ is the positive carrier of the negative frozen charge ν=-κ.
Thus this sum is exactly the integral against σ-ν. -/
noncomputable def gapIntegral (σ κ : Measure ℂ) (G : ℂ → ℝ) : ℝ :=
  (∫ z, G z ∂σ) + ∫ z, G z ∂κ

noncomputable def scalarD (σ κ : Measure ℂ) (T level dd : ℝ) : ℝ :=
  T * level - logEnergy σ - dd + logEnergy κ

private theorem integral_gap {μ σ κ : Measure ℂ} [IsFiniteMeasure μ]
    {G : ℂ → ℝ} {L : ℝ}
    (hG : ∀ z, G z = 2 * Real.pi * |z.im| - 2 * potC σ z + 2 * potC κ z - 2 * L)
    (hi : Integrable (fun z : ℂ => |z.im|) μ)
    (hσ : Integrable (potC σ) μ) (hκ : Integrable (potC κ) μ) :
    (∫ z, G z ∂μ) = 2 * Real.pi * (∫ z, |z.im| ∂μ) -
      2 * (∫ z, potC σ z ∂μ) + 2 * (∫ z, potC κ z ∂μ) - 2 * L * μ.real univ := by
  rw [integral_congr_ae (ae_of_all _ hG)]
  rw [integral_sub (f := fun z : ℂ => 2 * Real.pi * |z.im| - 2 * potC σ z + 2 * potC κ z)
      (g := fun _ => 2 * L)
      (((hi.const_mul (2 * Real.pi)).sub (hσ.const_mul 2)).add (hκ.const_mul 2))
      (integrable_const (2 * L)),
    integral_add (f := fun z : ℂ => 2 * Real.pi * |z.im| - 2 * potC σ z)
      (g := fun z => 2 * potC κ z)
      ((hi.const_mul (2 * Real.pi)).sub (hσ.const_mul 2)) (hκ.const_mul 2),
    integral_sub (f := fun z : ℂ => 2 * Real.pi * |z.im|) (g := fun z => 2 * potC σ z)
      (hi.const_mul (2 * Real.pi)) (hσ.const_mul 2)]
  simp only [integral_const_mul, integral_const, smul_eq_mul]
  ring

/-- Design-free energy elimination. With ν=-κ, logEnergy κ is I(ν), and
the field identity is G=2π|Im|+2U^σ+2U^ν-2L. Ball bounds provide every
integrability needed for the two integrations and Fubini; no energy identity
or integrated field equation is assumed. -/
theorem energy_difference {σ κ : Measure ℂ} [IsFiniteMeasure σ] [IsFiniteMeasure κ]
    {b A α T L : ℝ} {G : ℂ → ℝ}
    (hσ : BallMajA σ b A α) (hκ : BallMajA κ b A α)
    (hmσ : σ.real univ = T) (hmκ : κ.real univ = T)
    (hreal : ∀ᵐ z ∂κ, z.im = 0)
    (hG : ∀ z, G z = 2 * Real.pi * |z.im| - 2 * potC σ z + 2 * potC κ z - 2 * L) :
    logEnergy σ - logEnergy κ =
      1 / 2 * gapIntegral σ κ G - Real.pi * (∫ z, |z.im| ∂σ) + 2 * L * T := by
  have hσσ : Integrable logKernel (σ.prod σ) :=
    (tame_ball hσ le_rfl).integrable_prod (tame_ball hσ le_rfl)
  have hκκ : Integrable logKernel (κ.prod κ) :=
    (tame_ball hκ le_rfl).integrable_prod (tame_ball hκ le_rfl)
  have hσκ : Integrable logKernel (σ.prod κ) :=
    (tame_ball hσ le_rfl).integrable_prod (tame_ball hκ le_rfl)
  have hfirst := integral_gap hG (imag_integrable hσ)
    (pot_integrable_right hσσ) (pot_integrable_right hσκ)
  have hsecond := integral_gap hG (imag_integrable hκ)
    (pot_integrable_left hσκ) (pot_integrable_right hκκ)
  have himag : (∫ z : ℂ, |z.im| ∂κ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hreal] with z hz
    simp [hz]
  rw [himag, hmκ, ← mixed_swap hσκ] at hsecond
  rw [hmσ] at hfirst
  change (∫ z, G z ∂σ) = 2 * Real.pi * (∫ z, |z.im| ∂σ) -
    2 * energyC σ + 2 * (∫ z, potC κ z ∂σ) - 2 * L * T at hfirst
  change (∫ z, G z ∂κ) = 2 * Real.pi * 0 -
    2 * (∫ z, potC κ z ∂σ) + 2 * energyC κ - 2 * L * T at hsecond
  unfold logEnergy gapIntegral
  linarith

theorem decay_from_gap {σ κ : Measure ℂ} [IsFiniteMeasure σ] [IsFiniteMeasure κ]
    {b A α T L δ dd : ℝ} {G : ℂ → ℝ}
    (hσ : BallMajA σ b A α) (hκ : BallMajA κ b A α)
    (hmσ : σ.real univ = T) (hmκ : κ.real univ = T)
    (hreal : ∀ᵐ z ∂κ, z.im = 0)
    (hG : ∀ z, G z = 2 * Real.pi * |z.im| - 2 * potC σ z + 2 * potC κ z - 2 * L) :
    scalarD σ κ T (2 * L - δ) dd =
      Real.pi * (∫ z, |z.im| ∂σ) - 1 / 2 * gapIntegral σ κ G - dd - T * δ := by
  have he := energy_difference hσ hκ hmσ hmκ hreal hG
  unfold scalarD
  linarith

theorem level_lowering (σ κ : Measure ℂ) (T L δ dd : ℝ) :
    scalarD σ κ T (2 * L - δ) dd = scalarD σ κ T (2 * L) dd - T * δ := by
  unfold scalarD
  ring

#print axioms energy_difference
#print axioms decay_from_gap
#print axioms level_lowering

end CatalanCore.Uniform.Decay.Machine.Lowner.Energy
