module

public import Mathlib
public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Exists

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # Piece 3: the local solution at a simple end -/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix
open scoped Matrix.Norms.Operator

/-- **Piece 3.** The local solution at a simple end. `Ψ` is its value in the upper half plane and `Ψ'` in the lower; near the negative axis it is
multiplied by a lens factor. -/
theorem airy : ∃ (Ψ Ψ' : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (M M' : Matrix (Fin 2) (Fin 2) ℂ),
    Differentiable ℂ Ψ ∧ Differentiable ℂ Ψ' ∧ (∀ z, Ψ z = Ψ' z * !![1, 1; 0, 1]) ∧ (∀ z, IsUnit (Ψ z)) ∧ IsUnit M ∧ IsUnit M' ∧
    ∀ θ ∈ Ioo 0 (Real.pi / 2),
      Tendsto (fun z : ℂ => !![z ^ (1 / 4 : ℂ), 0; 0, z ^ (-1 / 4 : ℂ)] * Ψ z * !![Complex.exp (2 / 3 * z ^ (3 / 2 : ℂ)), 0; 0, Complex.exp (-(2 / 3 * z ^ (3 / 2 : ℂ)))])
        (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.arg ∧ z.arg ≤ Real.pi - θ}) (𝓝 M) ∧
      Tendsto (fun z : ℂ => !![z ^ (1 / 4 : ℂ), 0; 0, z ^ (-1 / 4 : ℂ)] * (Ψ z * !![1, 0; -1, 1]) * !![Complex.exp (2 / 3 * z ^ (3 / 2 : ℂ)), 0; 0, Complex.exp (-(2 / 3 * z ^ (3 / 2 : ℂ)))])
        (cobounded ℂ ⊓ 𝓟 {z | Real.pi / 3 + θ ≤ z.arg ∧ z.arg ≤ Real.pi}) (𝓝 M) ∧
      Tendsto (fun z : ℂ => !![z ^ (1 / 4 : ℂ), 0; 0, z ^ (-1 / 4 : ℂ)] * Ψ' z * !![Complex.exp (2 / 3 * z ^ (3 / 2 : ℂ)), 0; 0, Complex.exp (-(2 / 3 * z ^ (3 / 2 : ℂ)))])
        (cobounded ℂ ⊓ 𝓟 {z | -Real.pi + θ ≤ z.arg ∧ z.arg ≤ 0}) (𝓝 M') ∧
      Tendsto (fun z : ℂ => !![z ^ (1 / 4 : ℂ), 0; 0, z ^ (-1 / 4 : ℂ)] * (Ψ' z * !![1, 0; 1, 1]) * !![Complex.exp (2 / 3 * z ^ (3 / 2 : ℂ)), 0; 0, Complex.exp (-(2 / 3 * z ^ (3 / 2 : ℂ)))])
        (cobounded ℂ ⊓ 𝓟 {z | -Real.pi < z.arg ∧ z.arg ≤ -(Real.pi / 3 + θ)}) (𝓝 M') := by
  exact AiryProof.airy_proved

end CatalanCore.Uniform.Decay.Machine.RH
