module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.PairingOne

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open Matrix

theorem determinant_T₁_identity {p : Tuple} (hp : p.Adm) (hm : (Move.T₁.step p).Adm)
    {t k : ℂ} (hD : D p t k ≠ 0) :
    D (Move.T₁.step p) t k = (-1 : ℂ) ^ p.n * D p t k *
      (1 - dotProduct (fun c : Fin p.n => betaMoment (Move.T₁.step p) c)
        ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => rowMassIntegral p t k ((r : ℤ) - p.g)))) := by
  have hmat : (A (Move.T₁.step p) t k : Matrix (Fin p.n) (Fin p.n) ℂ) =
      -(A p t k + vecMulVec (fun r : Fin p.n => -rowMassIntegral p t k ((r : ℤ) - p.g))
        (fun c : Fin p.n => betaMoment (Move.T₁.step p) c)) := by
    rw [matrix_T₁_identity hp hm t k]
    ext r c
    simp only [Matrix.add_apply, Matrix.neg_apply, vecMulVec_apply, neg_mul]
    ring
  have hd := congrArg (fun M : Matrix (Fin p.n) (Fin p.n) ℂ => M.det) hmat
  change D (Move.T₁.step p) t k = _ at hd
  rw [Matrix.det_neg, det_add_vecMulVec _ hD] at hd
  have hneg : (fun r : Fin p.n => -rowMassIntegral p t k ((r : ℤ) - p.g)) =
      -(fun r : Fin p.n => rowMassIntegral p t k ((r : ℤ) - p.g)) := rfl
  rw [hneg, Matrix.mulVec_neg, dotProduct_neg] at hd
  simpa only [D, Fintype.card_fin, sub_eq_add_neg, mul_assoc] using hd

#print axioms determinant_T₁_identity
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
