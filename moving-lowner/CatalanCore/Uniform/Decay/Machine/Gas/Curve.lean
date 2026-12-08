module

public import CatalanCore.Uniform.Decay.Machine.EP
public import Mathlib.Analysis.InnerProductSpace.Laplacian

@[expose] public section

set_option linter.style.longLine false

/-! # The decay machine: curves -/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Filter Topology CatalanCore.Decay.WeakGas CatalanCore.Decay.TheoremA
  CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy CatalanCore.Decay.Confluent
open scoped Laplacian ContDiff

/-! ## A curve, and what it means for it to solve the equilibrium problem -/

/-- A curve for an equilibrium problem: its charge `σ`, its function `u = Re F`, its level `ℓ`, its contour `Γ`, the points `pt`
where its pieces end, and the deficit `dd` of its lattice sites. -/
structure Curve (ep : EP) where
  σ : Fin ep.nSp → Measure ℂ
  finite : ∀ k, IsFiniteMeasure (σ k)
  u : Fin ep.nSp → ℂ → ℝ
  ℓ : Fin ep.nSp → ℝ
  Γ : Fin ep.nSp → Contour
  pt : ℕ → ℝ
  dd : Fin ep.nSp → ℝ

namespace Curve

variable {ep : EP} (C : Curve ep)

/-- The mass `T_k` that the equilibrium problem prescribes. -/
noncomputable def _root_.CatalanCore.Uniform.Decay.Machine.EP.T (ep : EP) (k : Fin ep.nSp) : ℝ := ((ep.species k).mass : ℝ)

/-- The charge `σ_k`, carried to plane `p`. -/
noncomputable def plane (p : Fin ep.nPl) (k : Fin ep.nSp) : Measure ℂ :=
  (C.σ k).map fun z => ep.image p k (z, 0, 0)

instance (p : Fin ep.nPl) (k : Fin ep.nSp) : IsFiniteMeasure (C.plane p k) := by
  have := C.finite k
  unfold plane
  infer_instance

/-- The field `Φ_k` of the charge: the external field plus the field of `σ`. -/
noncomputable def Φ (k : Fin ep.nSp) (s : Site) : ℝ :=
  fieldPhi (X := fun _ => Site) (ep.gasV C.pt) ep.chargeR ep.chargeR C.plane ep.image k s

/-- What the charge alone should contribute to `u`: `u` minus the external field. -/
noncomputable def w (k : Fin ep.nSp) (z : ℂ) : ℝ := C.u k z - ep.gasV C.pt k (z, 0, 0)

/-- `D`: the energy of the curve. -/
noncomputable def D : ℝ :=
  dualValue ep.T C.ℓ C.dd (Qval ep.chargeR C.plane) + ∑ p, (ep.frozen p).energy C.pt

/-- `ψ` summed over the points that the map `φ_pk` sends to `a`, minus `ψ` at its poles. (Just `ψ a` when the map is the
identity.) -/
noncomputable def _root_.CatalanCore.Uniform.Decay.Machine.EP.pull (ep : EP) (p : Fin ep.nPl) (k : Fin ep.nSp) (ψ : ℂ → ℝ) (a : ℂ) : ℝ :=
  match ep.maps p k with
  | none => ψ a
  | some f => (∑ᶠ z ∈ {z | f.denomC.eval z ≠ 0 ∧ f.evalC z = a}, ψ z) - ∑ q ∈ f.poles, (f.mult q : ℝ) * ψ q

/-- The charge that species `k` sees, weighted by `ψ`. -/
noncomputable def charge (k : Fin ep.nSp) (ψ : ℂ → ℝ) : ℝ :=
  ∑ p, ep.chargeR p k * ∑ l, ep.chargeR p l * ∫ a, ep.pull p k ψ a ∂(C.plane p l)

/-- **The equations.** -/
structure Equations : Prop where
  /-- The masses are right. -/
  mass : ∀ k, (C.σ k).real Set.univ = ep.T k
  /-- Gauss's law, `Δw = -4π · charge`, tested against every smooth `ψ` of compact support. -/
  gauss : ∀ k, ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ z, C.w k z * Δ ψ z = -(4 * Real.pi) * C.charge k ψ
  /-- At infinity, `Φ - u` tends to the level. -/
  infinity : ∀ k, Tendsto (fun z => C.Φ k (z, 0, 0) - C.u k z) (cocompact ℂ) (𝓝 (C.ℓ k))

/-- **The inequality**: `u ≥ 0` on the contour. (The charge is a measure, so it is `≥ 0`.) -/
def Inequality : Prop := ∀ k, ∀ᵐ s ∂(C.Γ k).measure, 0 ≤ C.u k s.1 + ep.bankField k s

/-- **Regularity**: the equations make sense, and the integrals converge. -/
structure Regular (ρ α CN : ℝ) : Prop where
  /-- `w` is locally integrable, and continuous except at finitely many points. -/
  integrable : ∀ k, LocallyIntegrable (C.w k)
  continuous : ∀ k, ∃ P : Finset ℂ, ContinuousOn (C.w k) (P : Set ℂ)ᶜ
  /-- The charge is spread out. -/
  ball : ∃ b A : ℝ, 0 < b ∧ 0 ≤ A ∧ ∀ p k, BallMajA (C.plane p k) b A α
  /-- The contour integrals converge. -/
  tails : ∃ θ > 0, ∀ k, Integrable (fun s : Site => Real.exp (-θ * (C.u k s.1 + ep.bankField k s)) *
    ∏ p, (1 + ‖ep.image p k s‖) ^ defectBound ep.chargeR CN) (C.Γ k).measure
  /-- The lattice sites stay bounded, and `dd` is their deficit. -/
  sites : ∃ R : ℝ, ∀ (n : ℕ) k s, s ∈ ep.sites C.pt n k → ∀ p, ‖ep.image p k s‖ ≤ R
  deficit : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ k, ∑ s ∈ slotSites (ep.sites C.pt n k) (ep.confSites C.pt n k),
    max (C.ℓ k - fieldPhi (X := fun _ => Site) (ep.gasA ρ) ep.chargeR ep.chargeR C.plane ep.image k s.1) 0 ≤ n * (C.dd k + δ)
  /-- Opposite charges stay apart. -/
  apart : ∃ d0 : ℝ, 0 < d0 ∧ ∀ (n : ℕ) p k l (x y : Site), ep.chargeR p k * ep.chargeR p l < 0 →
    x ∈ (C.Γ k).support ∪ (ep.sites C.pt n k : Set Site) → y ∈ (C.Γ l).support ∪ (ep.sites C.pt n l : Set Site) →
    d0 ≤ ‖ep.image p k x - ep.image p l y‖

/-- **The curve solves the equilibrium problem.** -/
structure Solves (ρ α CN : ℝ) : Prop where
  equations : C.Equations
  inequality : C.Inequality
  regular : C.Regular ρ α CN

end Curve

end CatalanCore.Uniform.Decay.Machine
