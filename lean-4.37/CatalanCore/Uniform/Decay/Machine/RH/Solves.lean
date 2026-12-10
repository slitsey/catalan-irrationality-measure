module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit
public import CatalanCore.Uniform.Decay.Machine.RH.Airy
public import CatalanCore.Uniform.Decay.Machine.RH.HardEdge
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly
public import CatalanCore.Uniform.Decay.Machine.RH.Signs
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Construction

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # The curve solves the problem -/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-! ## The curve solves the problem -/

/-- **The curve of a Beta design solves its problem** (from pieces 1, 3, 4, 5, 6 and 7). -/
theorem curve_solves {P : Parameters} (hP : Admissible P) (C : Curve P) {ρ : ℝ} (hρ : C.Reaches ρ) :
    ∀ δ > (0 : ℝ), ∃ θ L : ℝ, 0 < L ∧ ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
      (∀ i < (Beta.word P).length, Beta.D (Beta.tuple P j i) (Complex.exp (φ * Complex.I)) k ≠ 0 ∧
        ‖Beta.D (Beta.tuple P j (i + 1)) (Complex.exp (φ * Complex.I)) k‖ ≤
          Real.exp ((((Beta.word P)[i]?.map fun m => P.n0 * C.exponent m).getD 0 + ε) * j) * ‖Beta.D (Beta.tuple P j i) (Complex.exp (φ * Complex.I)) k‖) ∧
      ∀ d : ℂ, ‖d‖ ≤ Real.exp (-ρ * j) → Beta.E P j (Complex.exp (φ * Complex.I)) k d ≠ 0 := by
  exact Solves.curve_solves_from_estimates hP C hρ

end CatalanCore.Uniform.Decay.Machine.RH

