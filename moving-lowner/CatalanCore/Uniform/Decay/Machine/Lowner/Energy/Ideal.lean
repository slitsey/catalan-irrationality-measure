module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Assembly
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Energy
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open MeasureTheory Set
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.ComplexEnergy

theorem idealRate_scalar (D : ClassDRationalDesign) (σ : Measure ℂ) [IsFiniteMeasure σ]
    (L dd : ℝ) {b A α : ℝ} (hσ : BallMajA σ b A α) :
    idealRate D σ L dd = scalarD σ D.nodeMeasure (D.blocks.totalMass : ℝ) (2*L) dd := by
  have he := curve_D D (chargeCurve D σ L 0 dd 0 []) hσ
    (frozen_valid D (resolve D 0))
  rw [frozenCarrier_eq_node,chargeCurve_energy] at he
  simpa only [chargeCurve,mul_zero,sub_zero] using he

theorem idealRate_from_gap (D : ClassDRationalDesign) (σ : Measure ℂ) [IsFiniteMeasure σ]
    {b A α L dd : ℝ} {G : ℂ → ℝ}
    (hσ : BallMajA σ b A α) (hκ : BallMajA D.nodeMeasure b A α)
    (hmσ : σ.real univ = (D.blocks.totalMass : ℝ))
    (hmκ : D.nodeMeasure.real univ = (D.blocks.totalMass : ℝ))
    (hreal : ∀ᵐ z ∂D.nodeMeasure, z.im = 0)
    (hG : ∀ z, G z = 2*Real.pi*|z.im| - 2*potC σ z + 2*potC D.nodeMeasure z - 2*L) :
    idealRate D σ L dd = Real.pi*(∫ z, |z.im| ∂σ) -
      1/2*gapIntegral σ D.nodeMeasure G - dd := by
  letI := finite_of_ball hκ
  rw [idealRate_scalar D σ L dd hσ]
  have h := decay_from_gap (δ := 0) (dd := dd) hσ hκ hmσ hmκ hreal hG
  simpa only [sub_zero,mul_zero] using h

#print axioms idealRate_from_gap
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy
