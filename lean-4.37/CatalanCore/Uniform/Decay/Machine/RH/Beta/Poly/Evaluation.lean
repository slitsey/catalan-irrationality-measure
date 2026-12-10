module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly.Physical

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open CatalanMeasure.Parametric Polynomial Matrix

/-- Evaluate the exact determinant polynomial at the displaced Catalan value. -/
theorem eval_deltaPoly_eq_proof {P : Parameters} (hP : Admissible P) {j : ℕ} (hj : 0 < j) (z : ℂ) :
    ((deltaPoly P j).map (algebraMap ℚ ℂ)).eval z =
      E P j 1 (-5) (z - (OAI.InternalCatalan.catalan : ℂ)) := by
  let f : ℚ[X] →+* ℂ := (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (algebraMap ℚ ℂ))
  change f (deltaPoly P j) = _
  rw [deltaPoly, RingHom.map_det, RingHom.mapMatrix_apply, E]
  congr 1
  ext r c
  change f (((X : ℚ[X]) • (measureCatalanMatrix P j).map C +
      (measureBaseMatrix P j).map C) r c) =
    entry (nominal P j) 1 (-5) r c +
      (z - (OAI.InternalCatalan.catalan : ℂ)) * (filteredCatalanCoeffRat P j r c : ℂ)
  rw [deltaPoly_matrix_entry, physical_entry_eq hP hj r c r.isLt]
  have hc := congrArg Complex.ofReal (filteredEntry_real_affine hP hj r.isLt c.isLt)
  push_cast at hc
  change ((X * C (filteredCatalanCoeffRat P j r c) + C (filteredEntryRat P 0 j r c) : ℚ[X]).map
      (algebraMap ℚ ℂ)).eval z = _
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, eq_ratCast]
  rw [← hc]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Beta

