module

public import CatalanCore.Uniform.Decay.Machine.Gas.OfCharge.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Filter Topology CatalanCore.Decay.WeakGas
  CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy
open scoped Laplacian ContDiff

namespace OfChargeAux

/-- The integrated fundamental solution, summed with the interaction charges. -/
theorem integral_potential_laplacian {ep : EP} (C : Curve ep) {b A α : ℝ}
    (hmap : ∀ p k, ep.maps p k = none)
    (hball : ∀ p k, BallMajA (C.plane p k) b A α)
    (k : Fin ep.nSp) (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ z, potential C k z * Δ ψ z = 2 * Real.pi * C.charge k ψ := by
  classical
  have hd : Continuous (Δ ψ) := (hψ.of_le (by simp)).continuous_laplacian
  have hdc : HasCompactSupport (Δ ψ) := PotentialAux.laplacian_compact hc
  have hi (p : Fin ep.nPl) (l : Fin ep.nSp) :
      Integrable (fun z => potC (C.plane p l) z * Δ ψ z) := by
    simpa only [smul_eq_mul] using
      (BallMajA.continuous_potC (hball p l)).locallyIntegrable.integrable_smul_right_of_hasCompactSupport hd hdc
  have his (p : Fin ep.nPl) : Integrable (fun z =>
      ∑ l, ep.chargeR p l * (potC (C.plane p l) z * Δ ψ z)) :=
    integrable_finsetSum _ fun l _ => (hi p l).const_mul _
  have he : (fun z => potential C k z * Δ ψ z) = fun z =>
      ∑ p, ep.chargeR p k * ∑ l, ep.chargeR p l * (potC (C.plane p l) z * Δ ψ z) := by
    funext z
    simp only [potential, Finset.sum_mul, mul_assoc]
  have hterm (p : Fin ep.nPl) (l : Fin ep.nSp) :
      ∫ z, potC (C.plane p l) z * Δ ψ z = 2 * Real.pi * ∫ a, ψ a ∂(C.plane p l) :=
    integral_potC_mul_laplacian (hball p l).b_pos (hball p l).A_nonneg (hball p l).α_pos
      (hball p l) ψ hψ hc
  rw [he, integral_finsetSum _ (fun p _ => (his p).const_mul _)]
  simp_rw [integral_const_mul, integral_finsetSum _ (fun l _ => (hi _ l).const_mul _),
    integral_const_mul, hterm]
  simp only [Curve.charge, EP.pull, hmap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro l hl
  ring

/-- Gauss's law is automatic when u is the field of the charge minus its level. -/
theorem gauss {ep : EP} (C : Curve ep) {b A α : ℝ}
    (hmap : ∀ p k, ep.maps p k = none)
    (hu : ∀ k z, C.u k z = C.Φ k (z, 0, 0) - C.ℓ k)
    (hball : ∀ p k, BallMajA (C.plane p k) b A α)
    (k : Fin ep.nSp) (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ z, C.w k z * Δ ψ z = -(4 * Real.pi) * C.charge k ψ := by
  have hd : Continuous (Δ ψ) := (hψ.of_le (by simp)).continuous_laplacian
  have hdc : HasCompactSupport (Δ ψ) := PotentialAux.laplacian_compact hc
  have hdi : Integrable (Δ ψ) := hd.integrable_of_hasCompactSupport hdc
  have hvi : Integrable (fun z => potential C k z * Δ ψ z) := by
    simpa only [smul_eq_mul] using
      (continuous_potential C hball k).locallyIntegrable.integrable_smul_right_of_hasCompactSupport hd hdc
  have he : (fun z => C.w k z * Δ ψ z) = fun z =>
      (-2 : ℝ) * (potential C k z * Δ ψ z) - C.ℓ k * Δ ψ z := by
    rw [w_eq C hmap hu k]
    funext z
    ring
  rw [he, integral_sub (hvi.const_mul (-2)) (hdi.const_mul (C.ℓ k)),
    integral_const_mul, integral_const_mul, integral_potential_laplacian C hmap hball k ψ hψ hc,
    TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport (hψ.of_le (by simp)) hc]
  ring

end OfChargeAux

namespace Curve

/-- At infinity the difference is already identically the prescribed level. -/
theorem ofCharge_infinity {ep : EP} (C : Curve ep)
    (hu : ∀ k z, C.u k z = C.Φ k (z, 0, 0) - C.ℓ k) (k : Fin ep.nSp) :
    Tendsto (fun z => C.Φ k (z, 0, 0) - C.u k z) (cocompact ℂ) (𝓝 (C.ℓ k)) := by
  have he : (fun z => C.Φ k (z, 0, 0) - C.u k z) = fun _ => C.ℓ k := by
    funext z
    rw [hu]
    ring
  rw [he]
  exact tendsto_const_nhds

/-- Every charge-defined curve on identity planes satisfies the complete equations.
The only supplied equation is its prescribed species mass. -/
theorem ofCharge_equations {ep : EP} (C : Curve ep) {b A α : ℝ}
    (hmap : ∀ p k, ep.maps p k = none)
    (hu : ∀ k z, C.u k z = C.Φ k (z, 0, 0) - C.ℓ k)
    (hmass : ∀ k, (C.σ k).real Set.univ = ep.T k)
    (hball : ∀ p k, BallMajA (C.plane p k) b A α) : C.Equations := by
  exact ⟨hmass, OfChargeAux.gauss C hmap hu hball, C.ofCharge_infinity hu⟩

end Curve

#print axioms OfChargeAux.integral_potential_laplacian
#print axioms OfChargeAux.gauss
#print axioms Curve.ofCharge_infinity
#print axioms Curve.ofCharge_equations

end CatalanCore.Uniform.Decay.Machine
