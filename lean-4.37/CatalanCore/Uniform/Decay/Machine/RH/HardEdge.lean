module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Edge

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # Piece 4: the local solution at the hard edge -/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix
open scoped Matrix.Norms.Operator

/-- The local solution at the hard edge, as a function of `s = √z`. -/
noncomputable def edge (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.cosh (2 * s), Complex.exp (-(2 * s)) / s; s * Complex.sinh (2 * s), -Complex.exp (-(2 * s))]

/-- **Piece 4.** The local solution at the hard edge: its jump at the negative axis, where `s` changes sign, and its size with and without the lens. -/
theorem hardEdge {s : ℂ} (hs : s ≠ 0) :
    edge s = edge (-s) * !![1, 2 / s; 0, 1] ∧ (edge s).det = -1 ∧
    !![1, 0; 0, s⁻¹] * (edge s * !![1, 0; -(s / 2), 1]) * !![Complex.exp (-(2 * s)), 0; 0, s * Complex.exp (2 * s)] = !![1 / 2, 1; 1 / 2, -1] ∧
    !![1, 0; 0, s⁻¹] * edge s * !![Complex.exp (-(2 * s)), 0; 0, s * Complex.exp (2 * s)] =
      !![1 / 2 + Complex.exp (-(4 * s)) / 2, 1; 1 / 2 - Complex.exp (-(4 * s)) / 2, -1] := by
  exact edge_matrix_identities hs

#print axioms hardEdge

end CatalanCore.Uniform.Decay.Machine.RH

