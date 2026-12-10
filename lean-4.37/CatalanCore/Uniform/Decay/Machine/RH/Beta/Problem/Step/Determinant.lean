module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Pairing

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open Matrix

/-- The exact determinant ratio for the T move. The remaining RH identification
is the value at zero of its normalized third row. -/
theorem determinant_T_identity {p : Tuple} (hp : p.Adm) (hm : (Move.T.step p).Adm)
    {t k : ℂ} (hD : D p t k ≠ 0) :
    D (Move.T.step p) t k = D p t k *
      (1 - dotProduct (fun c : Fin p.n => betaMoment p c)
        ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => rowCauchy p t k ((r : ℤ) - p.g) 0))) := by
  have hmat : (A (Move.T.step p) t k : Matrix (Fin p.n) (Fin p.n) ℂ) =
      A p t k + vecMulVec (fun r : Fin p.n => -rowCauchy p t k ((r : ℤ) - p.g) 0)
        (fun c : Fin p.n => betaMoment p c) := matrix_T_identity hp hm t k
  have hd := congrArg (fun M : Matrix (Fin p.n) (Fin p.n) ℂ => M.det) hmat
  change D (Move.T.step p) t k = _ at hd
  rw [det_add_vecMulVec _ hD] at hd
  have hneg : (fun r : Fin p.n => -rowCauchy p t k ((r : ℤ) - p.g) 0) =
      -(fun r : Fin p.n => rowCauchy p t k ((r : ℤ) - p.g) 0) := rfl
  rw [hneg, Matrix.mulVec_neg, dotProduct_neg] at hd
  simpa only [D, sub_eq_add_neg] using hd
#print axioms determinant_T_identity
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step


