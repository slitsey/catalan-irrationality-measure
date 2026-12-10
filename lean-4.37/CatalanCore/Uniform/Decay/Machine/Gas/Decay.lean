module

public import CatalanCore.Uniform.Decay.Machine.Gas.Curve
public import CatalanCore.Uniform.Decay.Machine.Gas.Decay.Assembly
public import CatalanCore.Uniform.Decay.Machine.Gas.Decay.Phi
public import CatalanCore.Uniform.Decay.Machine.Gas.Potential
public import CatalanCore.Uniform.Decay.Machine.Gas.Harmonic
public import CatalanCore.Uniform.Decay.Machine.Trial

@[expose] public section

set_option linter.style.longLine false

/-! # Proof of the hard theorem -/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Filter Topology CatalanCore.Decay.WeakGas CatalanCore.Decay.TheoremA
  CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy CatalanCore.Decay.Confluent
open scoped Laplacian ContDiff

/-- Off a finite set, `Φ - u` equals the level. -/
theorem Curve.phi_sub_u_eq {ep : EP} (C : Curve ep) {ρ α CN : ℝ} (hα : 0 < α) (hC : C.Solves ρ α CN) (k : Fin ep.nSp) :
    ∃ F : Finset ℂ, ∀ z ∉ F, C.Φ k (z, 0, 0) - C.u k z = C.ℓ k := by
  exact C.phi_sub_u_eq_aux hα hC k

/-- The statement of `gas_decay` in Main, word for word. -/
theorem gas_decay_proof (ep : EP) (N : ℕ → Fin ep.nSp → ℕ) {α CN : ℝ} (hα : 0 < α) (hCN : 0 ≤ CN)
    (hN : ∀ n k, |(N n k : ℝ) - n * ep.T k| ≤ CN) (ρ : ℝ) (C : Curve ep) (hC : C.Solves ρ α CN) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ep.Z C.pt C.Γ N α n ρ ≤ Real.exp (-(C.D - ε) * (n : ℝ) ^ 2) := by
  exact gas_decay_aux ep N hα hCN hN ρ C hC (C.phi_sub_u_eq hα hC)

#print axioms Curve.phi_sub_u_eq
#print axioms gas_decay_proof

end CatalanCore.Uniform.Decay.Machine
