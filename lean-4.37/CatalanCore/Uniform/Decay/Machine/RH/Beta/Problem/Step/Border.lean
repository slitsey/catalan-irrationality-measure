module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.EntryShifts

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open Matrix

/-- The one-row, one-column Schur complement used for the degree moves. -/
theorem determinant_border {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0)
    (u v : Fin n → ℂ) (d : ℂ) :
    (fromBlocks M (fun i (_ : Fin 1) => u i) (fun (_ : Fin 1) j => v j)
      (fun (_ _ : Fin 1) => d)).det = M.det * (d - dotProduct v (M⁻¹ *ᵥ u)) := by
  letI : Invertible M := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hM)
  let B : Matrix (Fin n) (Fin 1) ℂ := Matrix.of (fun i _ => u i)
  let C : Matrix (Fin 1) (Fin n) ℂ := Matrix.of (fun _ j => v j)
  let H : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of (fun _ _ => d)
  have hd := Matrix.det_fromBlocks₁₁ M B C H
  rw [Matrix.invOf_eq_nonsing_inv] at hd
  have hs : (H - C * M⁻¹ * B).det = d - dotProduct v (M⁻¹ *ᵥ u) := by
    rw [Matrix.det_unique, dotProduct_mulVec]
    rfl
  rw [hs] at hd
  exact hd

theorem determinant_n_identity {p : Tuple} {t k : ℂ} (hD : D p t k ≠ 0) :
    D (Move.n.step p) t k = D p t k *
      (entry p t k p.n p.n - dotProduct (fun c : Fin p.n => entry p t k p.n c)
        ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => entry p t k r p.n))) := by
  have hmat : (A (Move.n.step p) t k).submatrix
      (finSumFinEquiv : Fin p.n ⊕ Fin 1 ≃ Fin (p.n + 1)) finSumFinEquiv =
      fromBlocks (A p t k) (fun r (_ : Fin 1) => entry p t k r p.n)
        (fun (_ : Fin 1) c => entry p t k p.n c) (fun (_ _ : Fin 1) => entry p t k p.n p.n) := by
    ext r c
    rcases r with r | r <;> rcases c with c | c
    · rfl
    · fin_cases c; rfl
    · fin_cases r; rfl
    · fin_cases r; fin_cases c; rfl
  have hd := congrArg (fun M : Matrix (Fin p.n ⊕ Fin 1) (Fin p.n ⊕ Fin 1) ℂ => M.det) hmat
  have he := Matrix.det_submatrix_equiv_self
    (finSumFinEquiv : Fin p.n ⊕ Fin 1 ≃ Fin (p.n + 1)) (A (Move.n.step p) t k)
  calc
    D (Move.n.step p) t k = ((A (Move.n.step p) t k).submatrix
        (finSumFinEquiv : Fin p.n ⊕ Fin 1 ≃ Fin (p.n + 1)) finSumFinEquiv).det := he.symm
    _ = _ := hd
    _ = _ := determinant_border (A p t k) hD
      (fun r : Fin p.n => entry p t k r p.n) (fun c : Fin p.n => entry p t k p.n c)
      (entry p t k p.n p.n)

#print axioms determinant_n_identity
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
