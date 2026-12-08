module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner

open MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas

theorem frozen_energy_independent (D : ClassDRationalDesign) (pt qt : ℕ → ℝ) :
    (frozen D).energy pt = (frozen D).energy qt := by
  apply PiecewiseMeasure.energy_resolver_irrelevant
  intro p hp
  simp only [frozen, List.mem_append] at hp
  rcases hp with (hp | hp) | hp <;>
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- The ideal, unlowered dual value. It reads no contour or moving resolver. -/
noncomputable def idealRate (D : ClassDRationalDesign) (σ : Measure ℂ) (L dd : ℝ) : ℝ :=
  (D.blocks.totalMass : ℝ)*(2*L) - Qval (ep D).chargeR (fun _ _ => σ) - dd +
    (frozen D).energy (fun _ => 0)

theorem chargeCurve_energy (D : ClassDRationalDesign) (σ : Measure ℂ) [IsFiniteMeasure σ]
    (L δ dd x : ℝ) (Γ : Contour) :
    (chargeCurve D σ L δ dd x Γ).D = idealRate D σ L dd - (D.blocks.totalMass : ℝ)*δ := by
  have hp : (chargeCurve D σ L δ dd x Γ).plane = fun _ _ => σ := by
    funext p k
    exact chargeCurve_plane D σ L δ dd x Γ p k
  rw [Curve.D, hp, CatalanCore.Decay.TheoremA.dualValue,
    Fintype.sum_subsingleton _ (0 : Fin (ep D).nSp),
    Fintype.sum_subsingleton _ (0 : Fin (ep D).nSp),
    Fintype.sum_subsingleton _ (0 : Fin (ep D).nPl)]
  change (D.blocks.totalMass : ℝ)*(2*L-δ)-Qval (ep D).chargeR (fun _ _ => σ)-dd+
    (frozen D).energy (resolve D x) = _
  rw [frozen_energy_independent D (resolve D x) (fun _ => 0)]
  unfold idealRate
  ring

#print axioms chargeCurve_energy

end CatalanCore.Uniform.Decay.Machine.Lowner
