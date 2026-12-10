module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Params
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Sound
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Accuracy

@[expose] public section

set_option linter.style.longLine false

/-! # The evaluator's simple start: searches a grid for the root at `t = 1/2` -/
namespace CatalanCore.Uniform.Decay.Machine.Search

/-- The simple start: finite rational center, radius, and zero-free cell checks. -/
def start {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params) : Option (ℚ × ℚ) :=
  StartAux.run A lo hi p

theorem start_sound {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {p : Params} {c : ℚ × ℚ} (h : start A lo hi p = some c) :
    A.StartOK lo hi (toC c) p.ρ := by
  exact StartAux.run_sound h

theorem start_accurate {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {y : ℝ → ℂ} (hy : A.IsBranch x y) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ : ℚ, 0 < ρ → (ρ : ℝ) ≤ ρ₀ → ∃ M : ℕ, ∃ δ > (0 : ℝ), ∀ p : Params, p.ρ = ρ → p.M = M →
      ∀ lo hi : Fin n → ℚ, (∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i ∧ (hi i : ℝ) - lo i < δ) → (start A lo hi p).isSome := by
  exact StartAux.run_accurate hy

end CatalanCore.Uniform.Decay.Machine.Search

#print axioms CatalanCore.Uniform.Decay.Machine.Search.start
#print axioms CatalanCore.Uniform.Decay.Machine.Search.start_sound
#print axioms CatalanCore.Uniform.Decay.Machine.Search.start_accurate
