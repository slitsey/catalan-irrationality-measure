module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.CanonicalModel
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelZero
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.TransitionLimit
public import CatalanCore.Uniform.Decay.Machine.RH.Limit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

/-- Compactness applies uniformly to gap phase and the chosen closed phase arc. -/
theorem Charts.model_stability {P : Parameters} {C : Curve P} {δ θ L : ℝ} {D : Lenses}
    (X : Charts P C δ D) (hregular : Regular C θ L) (o : Offset P) (parity : Fin 2) :
    ∃ η > (0 : ℝ), ∃ B : ℝ, ∀ κ : ℂ, ‖κ‖ = 1 → ∀ φ ∈ Icc θ (θ + L),
      ∀ Q : Transition X.cover 4,
      (∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j,
        ‖Q.Q i j z - (X.modelTransition κ (Complex.exp (φ * Complex.I)) o parity).Q i j z‖ ≤ η) →
      (∀ h, Q.IsRow 0 h → ∀ i, ∀ z ∈ X.cover.U i, h i z = 0) ∧
      ∀ H : Fin X.count → ℂ → Mat,
        (∀ r, Q.IsRow (Pi.single r 1) fun i z => H i z r) →
        ∀ i, ∀ z ∈ X.V i, IsUnit (H i z) ∧ ‖H i z‖ ≤ B ∧ ‖(H i z)⁻¹‖ ≤ B := by
  classical
  let S := Metric.sphere (0 : ℂ) 1
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  let K := S × Icc θ (θ + L)
  let T : K → Transition X.cover 4 := fun p =>
    X.modelTransition p.1 (Complex.exp ((p.2 : ℝ) * Complex.I)) o parity
  have hunit : ∀ p : K, ‖(p.1 : ℂ)‖ = 1 := fun p => by simpa [S, Metric.mem_sphere, dist_zero_right] using p.1.property
  have hexp : ∀ φ : ℝ, ‖Complex.exp (φ * Complex.I)‖ = 1 := fun φ => by simp [Complex.norm_exp]
  obtain ⟨R, hR, hb⟩ := X.model_uniform_bound
  have hbound : ∀ p i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, ‖(T p).Q i j z‖ ≤ R := by
    intro p i j z hz
    exact hb _ _ (hunit p) (hexp _) o parity _ (X.modelTransition_eq _ _ (hunit p) (hexp _) o parity) i j z hz
  have hcont : ∀ p : K, ∀ ε > 0, ∀ᶠ p' in 𝓝 p, ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j,
      ‖(T p').Q i j z - (T p).Q i j z‖ ≤ ε := by
    intro p ε hε
    let f : K → ℂ × ℂ := fun q => ((q.1 : ℂ), Complex.exp ((q.2 : ℝ) * Complex.I))
    have hf : Continuous f := by dsimp [f, K, S]; fun_prop
    have hft : Tendsto f (𝓝 p) (𝓝[{q : ℂ × ℂ | ‖q.1‖ = 1 ∧ ‖q.2‖ = 1}] (f p)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hf.continuousAt, Eventually.of_forall (fun q => ⟨hunit q, hexp _⟩)⟩
    have he := hft.eventually (X.model_uniform_continuous X.modelTransition
      X.modelTransition_eq _ _ (hunit p) (hexp _) ε hε)
    filter_upwards [he] with q hq
    exact hq o parity
  have hzero : ∀ p h, (T p).IsRow 0 h → ∀ i, ∀ z ∈ X.cover.U i, h i z = 0 := by
    intro p
    exact X.model_zero hregular (hunit p) p.2.property o parity (T p)
      (X.modelTransition_eq _ _ (hunit p) (hexp _) o parity)
  obtain ⟨η, hη, B, h⟩ := limit X.cover X.V X.closed_V X.V_subset X.V_cover X.V_bounded X.V_top T R hbound hcont hzero
  refine ⟨η, hη, B, ?_⟩
  intro κ hκ φ hφ Q hQ
  let p : K := (⟨κ, by simpa [S, Metric.mem_sphere, dist_zero_right] using hκ⟩, ⟨φ, hφ⟩)
  exact h p Q hQ

end Solves
end CatalanCore.Uniform.Decay.Machine.RH

