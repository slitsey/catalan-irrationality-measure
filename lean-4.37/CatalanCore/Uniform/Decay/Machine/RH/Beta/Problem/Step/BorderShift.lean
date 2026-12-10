module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Border

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open Matrix

theorem determinant_ng_identity {p : Tuple} {t k : ℂ} (hD : D p t k ≠ 0) :
    (Equiv.Perm.sign (finRotate (p.n + 1)) : ℂ) * D (Move.ng.step p) t k = D p t k *
      (entry (Move.ng.step p) t k 0 p.n -
        dotProduct (fun c : Fin p.n => entry (Move.ng.step p) t k 0 c)
          ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => entry p t k r p.n))) := by
  let N : Matrix (Fin (p.n + 1)) (Fin (p.n + 1)) ℂ :=
    (A (Move.ng.step p) t k).submatrix (finRotate (p.n + 1)) id
  have hmat : N.submatrix (finSumFinEquiv : Fin p.n ⊕ Fin 1 ≃ Fin (p.n + 1)) finSumFinEquiv =
      fromBlocks (A p t k) (fun r (_ : Fin 1) => entry p t k r p.n)
        (fun (_ : Fin 1) c => entry (Move.ng.step p) t k 0 c)
        (fun (_ _ : Fin 1) => entry (Move.ng.step p) t k 0 p.n) := by
    ext r c
    rcases r with r | r <;> rcases c with c | c
    · change entry (Move.ng.step p) t k (finRotate (p.n + 1) (Fin.castAdd 1 r)).val c.val = _
      have hr : finRotate (p.n + 1) (Fin.castAdd 1 r) = r.succ := finRotate_of_lt r.isLt
      rw [hr]
      exact entry_ng_identity p t k r c
    · fin_cases c
      change entry (Move.ng.step p) t k (finRotate (p.n + 1) (Fin.castAdd 1 r)).val p.n = _
      have hr : finRotate (p.n + 1) (Fin.castAdd 1 r) = r.succ := finRotate_of_lt r.isLt
      rw [hr]
      exact entry_ng_identity p t k r p.n
    · fin_cases r
      change entry (Move.ng.step p) t k (finRotate (p.n + 1) (Fin.last p.n)).val c.val = _
      rw [finRotate_last]
      rfl
    · fin_cases r
      fin_cases c
      change entry (Move.ng.step p) t k (finRotate (p.n + 1) (Fin.last p.n)).val p.n = _
      rw [finRotate_last]
      rfl
  have hd := congrArg (fun M : Matrix (Fin p.n ⊕ Fin 1) (Fin p.n ⊕ Fin 1) ℂ => M.det) hmat
  have he := Matrix.det_submatrix_equiv_self
    (finSumFinEquiv : Fin p.n ⊕ Fin 1 ≃ Fin (p.n + 1)) N
  have hN : N.det = (Equiv.Perm.sign (finRotate (p.n + 1)) : ℂ) * D (Move.ng.step p) t k :=
    Matrix.det_permute (finRotate (p.n + 1)) (A (Move.ng.step p) t k)
  calc
    _ = N.det := hN.symm
    _ = _ := he.symm
    _ = _ := hd
    _ = _ := determinant_border (A p t k) hD
      (fun r : Fin p.n => entry p t k r p.n)
      (fun c : Fin p.n => entry (Move.ng.step p) t k 0 c)
      (entry (Move.ng.step p) t k 0 p.n)

#print axioms determinant_ng_identity
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
