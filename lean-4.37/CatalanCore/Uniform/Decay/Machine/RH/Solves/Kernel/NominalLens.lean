module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Vectors
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Openings

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Matrix CatalanMeasure.Parametric
attribute [local instance] Classical.propDecidable

def zeroOffset (P : Parameters) : Offset P := ⟨0, by omega⟩

noncomputable def nominalFirst (P : Parameters) (D : Lenses) (j : ℕ) (k z : ℂ) : ℂ :=
  Beta.z₂ z ^ (2 * (Beta.nominal P j).g) *
    (if z ∈ D.left then 1 else if z ∈ D.right then k else 0)

noncomputable def nominalRow (P : Parameters) (D : Lenses) (j : ℕ) (t z : ℂ) : ℂ :=
  signedOpening D.rowLeft (rawRowWeight (Beta.nominal P j) t false z) z +
    signedOpening D.rowRight (rawRowWeight (Beta.nominal P j) t true z) z

noncomputable def nominalColumn (P : Parameters) (D : Lenses) (j : ℕ) (z : ℂ) : ℂ :=
  let p := Beta.nominal P j
  signedOpening D.column (z ^ p.b * (1 - z) ^ p.q) z

theorem lensMatrix_zeroOffset (P : Parameters) (D : Lenses) (j : ℕ) (t k z : ℂ) :
    lensMatrix P D j t k (zeroOffset P) z =
      (1 + single 1 0 (nominalFirst P D j k z)) *
      (1 + single 2 0 (nominalRow P D j t z)) *
      (1 + single 3 2 (nominalColumn P D j z)) := by
  simp only [lensMatrix, zeroOffset, Beta.tuple, List.take_zero, List.foldl_nil,
    nominalFirst, nominalRow, nominalColumn]

theorem nominal_column_mul_row {P : Parameters} {C : Curve P} {D : Lenses} {δ : ℝ}
    (hD : D.Adapted C δ) (j : ℕ) (t z : ℂ) :
    nominalColumn P D j z * nominalRow P D j t z = 0 := by
  exact column_times_rowOpening_eq_zero hD _ _ _ z

/-- The diagonal scalar of the common outer matrix. -/
noncomputable def outerEntry {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) (a : Fin 4) : ℂ :=
  Complex.exp ((P.n0 * j : ℝ) * phase C a z) * (![1, freePhase C j, 1, 1] : Fin 4 → ℂ) a

theorem outer_eq_diagonal {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) :
    outer C j z = diagonal (outerEntry C j z) := rfl

theorem outerEntry_ne_zero {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) (a : Fin 4) :
    outerEntry C j z a ≠ 0 := by
  fin_cases a <;> simp [outerEntry, freePhase, Complex.exp_ne_zero]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
