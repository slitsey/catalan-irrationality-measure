module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Balance
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Frozen
public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Field
public import CatalanCore.Uniform.Decay.Machine.Gas.Curve
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open MeasureTheory Set
open CatalanCore.Uniform.Decay.Class
open CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy
open CatalanCore.Decay.WeakGas CatalanCore.Decay.TheoremA CatalanCore.Zeta5.Energy

theorem curve_plane (D : ClassDRationalDesign) (C : Curve (ep D)) :
    C.plane 0 0 = C.σ 0 := by
  change Measure.map (fun z : ℂ => z) (C.σ 0) = _
  exact Measure.map_id

/-- This identifies the scalar energy with the actual machine Curve.D,
including its Qval and the signed PiecewiseMeasure.energy term. -/
theorem curve_D (D : ClassDRationalDesign) (C : Curve (ep D))
    {b A α : ℝ} (hσ : BallMajA (C.σ 0) b A α)
    (hf : ∀ p ∈ frozen D, p.dens ≤ 0 ∧ p.lo.val C.pt ≤ p.hi.val C.pt) :
    C.D = scalarD (C.σ 0) (frozenCarrier (frozen D) C.pt)
      ((D.blocks.totalMass : ℚ) : ℝ) (C.ℓ 0) (C.dd 0) := by
  letI := C.finite 0
  have hi : Integrable logKernel ((C.σ 0).prod (C.σ 0)) :=
    (tame_ball hσ le_rfl).integrable_prod (tame_ball hσ le_rfl)
  have he : pairInt (C.plane 0) (fun z w : ℂ => Real.log ‖z-w‖) 0 0 = energyC (C.σ 0) := by
    unfold pairInt
    rw [curve_plane]
    unfold energyC potC
    exact integral_prod _ hi
  unfold Curve.D dualValue Qval trialEnergy
  simp only [Fintype.sum_subsingleton _ (0 : Fin (ep D).nSp),
    Fintype.sum_subsingleton _ (0 : Fin (ep D).nPl), chargeR_eq_one, one_mul, curve_plane]
  rw [he]
  change (D.blocks.totalMass : ℝ) * C.ℓ 0 - (-energyC (C.σ 0)) - C.dd 0 +
    (frozen D).energy C.pt = _
  rw [frozen_energy _ _ hf]
  unfold scalarD logEnergy
  ring

#print axioms curve_D
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy
