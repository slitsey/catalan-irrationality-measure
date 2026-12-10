module

public import CatalanCore.Uniform.Decay.Machine.RH.Hard.Proof

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # Piece 2: the hard theorem -/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix
open scoped Matrix.Norms.Operator

/-! ## 2. The hard theorem -/

/-- **Piece 2, THE HARD THEOREM.** `D j i t k` are determinants, at size `j` and step `i ≤ W` of the way to size `j + 1`, with weights `t` and `k`; `E j t k d` is the
determinant at size `j` and distance `d` from the centre, a polynomial of degree at most `n j` in each of `t`, `k`, `d`. Suppose that for every `δ > 0`,
for `t` on some arc of the unit circle and `|k| ≤ exp (-δ j)`, no determinant is zero and step `i` multiplies it by at most `exp (Γ i · j)`.
Then at every fixed `t₀` and `k₀` the determinants decay at rate `-½ ∑ Γ`, for `|d| ≤ exp (-ρ j)`. -/
theorem rh_decay (W n : ℕ) (D : ℕ → ℕ → ℂ → ℂ → ℂ) (E : ℕ → ℂ → ℂ → ℂ → ℂ) (Γ : ℕ → ℝ) (ρ : ℝ)
    (hnext : ∀ j t k, D j W t k = D (j + 1) 0 t k) (hE : ∀ j t k, E j t k 0 = D j 0 t k)
    (hpoly : ∀ j, ∃ p : MvPolynomial (Fin 3) ℂ, (∀ i, p.degreeOf i ≤ n * j) ∧ ∀ t k d, MvPolynomial.eval ![t, k, d] p = E j t k d)
    (hsolved : ∀ δ > (0 : ℝ), ∃ θ L : ℝ, 0 < L ∧ ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
      (∀ i < W, D j i (Complex.exp (φ * Complex.I)) k ≠ 0 ∧
        ‖D j (i + 1) (Complex.exp (φ * Complex.I)) k‖ ≤ Real.exp ((Γ i + ε) * j) * ‖D j i (Complex.exp (φ * Complex.I)) k‖) ∧
      ∀ d : ℂ, ‖d‖ ≤ Real.exp (-ρ * j) → E j (Complex.exp (φ * Complex.I)) k d ≠ 0) (t₀ k₀ : ℂ) :
    ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ d : ℂ, ‖d‖ ≤ Real.exp (-ρ * j) →
      ‖E j t₀ k₀ d‖ ≤ Real.exp (((∑ i ∈ Finset.range W, Γ i) / 2 + ε) * (j : ℝ) ^ 2) := by
  exact Hard.rh_decay_proof W n D E Γ ρ hnext hE hpoly hsolved t₀ k₀

#print axioms rh_decay

end CatalanCore.Uniform.Decay.Machine.RH

