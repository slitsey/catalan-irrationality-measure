module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.CompactModel

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

/-- Compact model stability transfers to every exact transition system for large size. -/
theorem Charts.eventual_stability {P : Parameters} {C : Curve P} {δ θ L : ℝ} {D : Lenses}
    (X : Charts P C δ D) (hregular : Regular C θ L) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ,
      ‖k‖ ≤ Real.exp (-δ * n) → ∀ o (Q : Transition X.cover 4),
      (∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
        Q.Q i j z = (X.chart i).F n (Complex.exp (φ * Complex.I)) k o z *
          ((X.chart j).F n (Complex.exp (φ * Complex.I)) k o z)⁻¹) →
      (∀ h, Q.IsRow 0 h → ∀ i, ∀ z ∈ X.cover.U i, h i z = 0) ∧
      ∀ H : Fin X.count → ℂ → Mat,
        (∀ r, Q.IsRow (Pi.single r 1) fun i z => H i z r) →
        ∀ i, ∀ z ∈ X.V i, IsUnit (H i z) ∧ ‖H i z‖ ≤ B ∧ ‖(H i z)⁻¹‖ ≤ B := by
  classical
  have hp : ∀ o : Offset P, ∀ parity : Fin 2, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      (⟨n % 2, Nat.mod_lt n (by norm_num)⟩ : Fin 2) = parity →
      ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * n) →
      ∀ Q : Transition X.cover 4,
      (∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
        Q.Q i j z = (X.chart i).F n (Complex.exp (φ * Complex.I)) k o z *
          ((X.chart j).F n (Complex.exp (φ * Complex.I)) k o z)⁻¹) →
      (∀ h, Q.IsRow 0 h → ∀ i, ∀ z ∈ X.cover.U i, h i z = 0) ∧
      ∀ H : Fin X.count → ℂ → Mat,
        (∀ r, Q.IsRow (Pi.single r 1) fun i z => H i z r) →
        ∀ i, ∀ z ∈ X.V i, IsUnit (H i z) ∧ ‖H i z‖ ≤ B ∧ ‖(H i z)⁻¹‖ ≤ B := by
    intro o parity
    obtain ⟨η, hη, B, hb⟩ := X.model_stability hregular o parity
    refine ⟨B, ?_⟩
    filter_upwards [X.transition_converges X.modelTransition X.modelTransition_eq η hη] with n hn
    intro hparity φ hφ k hk Q hQ
    have ht : ‖Complex.exp (φ * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
    apply hb _ (gapPhase_norm C n) φ hφ Q
    simpa only [hparity] using hn _ ht k hk o Q hQ
  choose B hb using hp
  let R : ℝ := ∑ o : Offset P, ∑ parity : Fin 2, |B o parity|
  have hBR : ∀ o parity, B o parity ≤ R := by
    intro o parity
    apply (le_abs_self _).trans
    apply (Finset.single_le_sum (fun p _ => abs_nonneg (B o p)) (Finset.mem_univ parity)).trans
    exact Finset.single_le_sum (fun q _ => Finset.sum_nonneg (fun p _ => abs_nonneg (B q p))) (Finset.mem_univ o)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ o parity,
      (⟨n % 2, Nat.mod_lt n (by norm_num)⟩ : Fin 2) = parity →
      ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * n) →
      ∀ Q : Transition X.cover 4,
      (∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
        Q.Q i j z = (X.chart i).F n (Complex.exp (φ * Complex.I)) k o z *
          ((X.chart j).F n (Complex.exp (φ * Complex.I)) k o z)⁻¹) →
      (∀ h, Q.IsRow 0 h → ∀ i, ∀ z ∈ X.cover.U i, h i z = 0) ∧
      ∀ H : Fin X.count → ℂ → Mat,
        (∀ r, Q.IsRow (Pi.single r 1) fun i z => H i z r) →
        ∀ i, ∀ z ∈ X.V i, IsUnit (H i z) ∧ ‖H i z‖ ≤ B o parity ∧ ‖(H i z)⁻¹‖ ≤ B o parity := by
    rw [Filter.eventually_all]
    intro o
    rw [Filter.eventually_all]
    exact hb o
  refine ⟨R, ?_⟩
  filter_upwards [hall] with n hn
  intro φ hφ k hk o Q hQ
  obtain ⟨hz, hm⟩ := hn o ⟨n % 2, Nat.mod_lt n (by norm_num)⟩ rfl φ hφ k hk Q hQ
  refine ⟨hz, ?_⟩
  intro H hH i z hzV
  obtain ⟨hu, hnorm, hinv⟩ := hm H hH i z hzV
  exact ⟨hu, hnorm.trans (hBR _ _), hinv.trans (hBR _ _)⟩

end Solves
end CatalanCore.Uniform.Decay.Machine.RH
