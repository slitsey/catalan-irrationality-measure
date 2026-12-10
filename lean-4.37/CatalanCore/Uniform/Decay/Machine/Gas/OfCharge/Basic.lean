module

public import CatalanCore.Uniform.Decay.Machine.Gas.Curve
public import CatalanCore.Uniform.Decay.Machine.Gas.Potential
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Filter Topology CatalanCore.Decay.WeakGas
  CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy
open scoped Laplacian ContDiff

namespace OfChargeAux

/-- The total logarithmic potential seen by one species on the identity planes. -/
noncomputable def potential {ep : EP} (C : Curve ep) (k : Fin ep.nSp) (z : ℂ) : ℝ :=
  ∑ p, ep.chargeR p k * ∑ l, ep.chargeR p l * potC (C.plane p l) z

/-- Defining u from the charge cancels the external field identically. -/
theorem w_eq {ep : EP} (C : Curve ep)
    (hmap : ∀ p k, ep.maps p k = none)
    (hu : ∀ k z, C.u k z = C.Φ k (z, 0, 0) - C.ℓ k) (k : Fin ep.nSp) :
    C.w k = fun z => -2 * potential C k z - C.ℓ k := by
  funext z
  simp only [Curve.w, hu, Curve.Φ, fieldPhi, trialPot, EP.image, hmap, potential]
  ring

/-- Ball-majorized charge potentials are continuous everywhere. -/
theorem continuous_potential {ep : EP} (C : Curve ep) {b A α : ℝ}
    (hball : ∀ p k, BallMajA (C.plane p k) b A α) (k : Fin ep.nSp) :
    Continuous (potential C k) := by
  unfold potential
  apply continuous_finsetSum
  intro p hp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro l hl
  exact continuous_const.mul (BallMajA.continuous_potC (hball p l))

end OfChargeAux

namespace Curve

/-- The charge-defined w has no exceptional points when all maps are identity. -/
theorem ofCharge_continuous {ep : EP} (C : Curve ep) {b A α : ℝ}
    (hmap : ∀ p k, ep.maps p k = none)
    (hu : ∀ k z, C.u k z = C.Φ k (z, 0, 0) - C.ℓ k)
    (hball : ∀ p k, BallMajA (C.plane p k) b A α) (k : Fin ep.nSp) :
    Continuous (C.w k) := by
  rw [OfChargeAux.w_eq C hmap hu k]
  exact (continuous_const.mul (OfChargeAux.continuous_potential C hball k)).sub continuous_const

/-- The first regularity field follows directly from the charge definition. -/
theorem ofCharge_integrable {ep : EP} (C : Curve ep) {b A α : ℝ}
    (hmap : ∀ p k, ep.maps p k = none)
    (hu : ∀ k z, C.u k z = C.Φ k (z, 0, 0) - C.ℓ k)
    (hball : ∀ p k, BallMajA (C.plane p k) b A α) :
    ∀ k, LocallyIntegrable (C.w k) := fun k =>
  (C.ofCharge_continuous hmap hu hball k).locallyIntegrable

/-- The second regularity field, with the empty exceptional set. -/
theorem ofCharge_continuousOff {ep : EP} (C : Curve ep) {b A α : ℝ}
    (hmap : ∀ p k, ep.maps p k = none)
    (hu : ∀ k z, C.u k z = C.Φ k (z, 0, 0) - C.ℓ k)
    (hball : ∀ p k, BallMajA (C.plane p k) b A α) :
    ∀ k, ∃ P : Finset ℂ, ContinuousOn (C.w k) (P : Set ℂ)ᶜ := by
  intro k
  exact ⟨∅, (C.ofCharge_continuous hmap hu hball k).continuousOn⟩

/-- The ball field, including degenerate empty plane/species index types. -/
theorem ofCharge_ball {ep : EP} (C : Curve ep) {b A α : ℝ}
    (hball : ∀ p k, BallMajA (C.plane p k) b A α) :
    ∃ b A : ℝ, 0 < b ∧ 0 ≤ A ∧ ∀ p k, BallMajA (C.plane p k) b A α := by
  classical
  by_cases hI : Nonempty (Fin ep.nPl × Fin ep.nSp)
  · obtain ⟨⟨p, k⟩⟩ := hI
    exact ⟨b, A, (hball p k).b_pos, (hball p k).A_nonneg, hball⟩
  · refine ⟨1, 0, by norm_num, le_rfl, ?_⟩
    intro p k
    exact (hI ⟨(p,k)⟩).elim

end Curve

#print axioms OfChargeAux.w_eq
#print axioms Curve.ofCharge_continuous
#print axioms Curve.ofCharge_integrable
#print axioms Curve.ofCharge_continuousOff
#print axioms Curve.ofCharge_ball

end CatalanCore.Uniform.Decay.Machine
