module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Det

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # Piece 6, second half: the Riemann–Hilbert problem of a Beta determinant -/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace Beta

/-! ### The Riemann–Hilbert problem -/

noncomputable def sq (τ : ℂ) : ℂ := (τ - 1) ^ (1 / 2 : ℂ) * (τ + 1) ^ (1 / 2 : ℂ)
noncomputable def z₁ (τ : ℂ) : ℂ := τ - sq τ
noncomputable def z₂ (τ : ℂ) : ℂ := τ + sq τ

/-- The jump near a real point `x`. -/
noncomputable def jump (p : Tuple) (t k : ℂ) (x : ℝ) (τ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let d := 2 * Real.pi * Complex.I * ((1 - 1 / τ) ^ p.h * τ ^ (-p.C) / sq τ)
  let row (w₁ w₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, d * w₂ * z₂ τ ^ (-p.g), 0; 0, 1, d * w₁ * z₁ τ ^ (-p.g), 0; 0, 0, 1, 0; 0, 0, 0, 1]
  if x < -1 then row (-1 / 2) (-1 / 2)
  else if x < 0 then !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  else if x < 1 then !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, τ ^ p.b * (1 - τ) ^ p.q; 0, 0, 0, 1]
  else row (-(t * k) / 4) (-t / 4)

/-- A row solution of the problem with value `a` at infinity. -/
structure IsRow (p : Tuple) (t k : ℂ) (a : Fin 4 → ℂ) (v : ℂ → Fin 4 → ℂ) : Prop where
  holo : DifferentiableOn ℂ v {z | z.im ≠ 0}
  jump : ∀ x : ℝ, x ≠ -1 → x ≠ 0 → x ≠ 1 → ∃ F : ℂ → Fin 4 → ℂ, AnalyticAt ℂ F x ∧
    ∀ᶠ z in 𝓝 (x : ℂ), (0 < z.im → v z = F z) ∧ (z.im < 0 → v z ᵥ* Beta.jump p t k x z = F z)
  zero : ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : ℂ), z.im ≠ 0 → ‖v z‖ ≤ C
  one : ∃ C : ℝ, ∀ᶠ z in 𝓝 (1 : ℂ), z.im ≠ 0 → ‖v z‖ ≤ C
  neg_one : ∃ C : ℝ, ∀ᶠ z in 𝓝 (-1 : ℂ), z.im ≠ 0 → ‖v z 0‖ ≤ C ∧ ‖v z 1‖ ≤ C ∧ ‖v z 2‖ ≤ C * ‖z + 1‖ ^ (-1 / 2 : ℝ) ∧ ‖v z 3‖ ≤ C
  infty : Tendsto (fun z => ![v z 0 / z ^ p.n, v z 1 / z, v z 2, v z 3 * z ^ p.n]) (cobounded ℂ ⊓ 𝓟 {z | z.im ≠ 0}) (𝓝 a)

/-- A matrix solution of the problem. -/
def IsSol (p : Tuple) (t k : ℂ) (Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ) : Prop := ∀ r, IsRow p t k (Pi.single r 1) fun z => Y z r



/-- The entry of the solution that gives the effect of a step, up to the factor `Move.factor`. -/
noncomputable def Move.value (p : Tuple) (Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ) : Move → ℂ → ℂ
  | .n, z => z * (z ^ p.n * Y z 0 3)
  | .ng, z => z * (z ^ p.n * Y z 1 3)
  | .b, z => Y z 3 3
  | .q, z => (Y z)⁻¹ 3 3
  | .T, z => Y z 2 2
  | .T₁, z => (Y z)⁻¹ 2 2

/-- Where it is evaluated. -/
noncomputable def Move.place : Move → Filter ℂ
  | .n | .ng => cobounded ℂ ⊓ 𝓟 {z | z.im ≠ 0}
  | .b | .T => 𝓝 0 ⊓ 𝓟 {z | z.im ≠ 0}
  | .q | .T₁ => 𝓝 1 ⊓ 𝓟 {z | z.im ≠ 0}

noncomputable def Move.factor (p : Tuple) : Move → ℝ
  | .n => 2 * Real.pi * 2 ^ p.n
  | .ng => 4 * Real.pi
  | _ => 1


/-- The kernel of the disc. -/
noncomputable def kernel (p : Tuple) (t k ξ η : ℂ) : ℂ :=
  ∑ c : Fin p.n, ∑ r : Fin p.n, ξ ^ (c : ℕ) * (A p t k)⁻¹ c r * (Polynomial.Chebyshev.T ℂ ((r : ℤ) - p.g)).eval η


/-- The density of the disc. -/
noncomputable def density (p : Tuple) (ξ : ℂ) : ℂ := (1 - ξ) ^ (p.h + p.q) * ξ ^ (-(p.C - p.b + p.h)) * (1 - ξ ^ 2) ^ (-1 / 2 : ℂ)

/-- A loop, from its upper half. -/
noncomputable def loop (γ : ℝ → ℂ) : Set ℂ := γ '' Icc 0 1 ∪ (starRingEnd ℂ) '' (γ '' Icc 0 1)


end Beta

end CatalanCore.Uniform.Decay.Machine.RH
