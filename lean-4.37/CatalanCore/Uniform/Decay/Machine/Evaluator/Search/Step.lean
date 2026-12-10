module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Params
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Step.Estimates
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Step.Accurate

@[expose] public section

set_option linter.style.longLine false

/-! # The evaluator's simple step: always succeeds when the step is short -/
namespace CatalanCore.Uniform.Decay.Machine.Search

/-- The exact rational constant fallback, with one Newton correction and checked bounds. -/
def step {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params) (a b : ℚ) (w : ℚ × ℚ) : Option Step := StepAux.run A lo hi p a b w

theorem step_sound {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {p : Params} {a b : ℚ} {w : ℚ × ℚ} {s : Step}
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (h : step A lo hi p a b w = some s) : s.Sound A lo hi p a b w := by
  exact StepAux.run_sound ha hb h

theorem step_accurate {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {y : ℝ → ℂ} (hy : A.IsBranch x y) {η : ℝ} (hη : 0 < η) {ε : ℚ} (hε : 0 < ε) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ : ℚ, 0 < ρ → (ρ : ℝ) ≤ ρ₀ → ∃ h > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : Params, p.ρ = ρ → p.ε = ε →
      ∀ lo hi : Fin n → ℚ, (∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i ∧ (hi i : ℝ) - lo i < δ) →
        ∀ (a b : ℚ) (w : ℚ × ℚ), η ≤ a → (a : ℝ) ≤ 1 - η → η ≤ b → (b : ℝ) ≤ 1 - η → |(b : ℝ) - a| ≤ h → ‖toC w - y a‖ ≤ ρ →
          (step A lo hi p a b w).isSome :=
  step_accurate_aux hy hη hε

#print axioms step_sound
#print axioms step_accurate

end CatalanCore.Uniform.Decay.Machine.Search
