module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.EntryShifts
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.LastRow

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open Matrix

theorem norm_intUnit_cast (u : ℤˣ) : ‖(u : ℂ)‖ = 1 := by
  change ‖((u : ℤ) : ℂ)‖ = 1
  rcases Int.isUnit_eq_one_or u.isUnit with h | h <;> rw [h] <;> norm_num

theorem norm_det_permute_columns {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (e : Equiv.Perm (Fin n)) : ‖(M.submatrix id e).det‖ = ‖M.det‖ := by
  rw [Matrix.det_permute', norm_mul, norm_intUnit_cast, one_mul]

theorem determinant_update_column {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.det ≠ 0) (j : Fin n) (u : Fin n → ℂ) :
    (M.updateCol j u).det = M.det * (M⁻¹ *ᵥ u) j := by
  have hh := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer M u (isUnit_iff_ne_zero.mpr hM)) j
  simpa only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] using hh.symm

theorem determinant_b_norm_identity {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0) :
    ‖D (Move.b.step p) t k‖ = ‖D p t k‖ *
      ‖((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => entry (Move.b.step p) t k r 0)) (lastIndex p hp)‖ := by
  letI : NeZero p.n := ⟨by have hn := hp.1; omega⟩
  let u : Fin p.n → ℂ := fun r => entry (Move.b.step p) t k r 0
  let M : Matrix (Fin p.n) (Fin p.n) ℂ := (A p t k).updateCol (lastIndex p hp) u
  have hrot0 : (finRotate p.n).symm 0 = lastIndex p hp := by
    apply (finRotate p.n).symm_apply_eq.mpr
    symm
    rw [finRotate_apply]
    apply Fin.ext
    change ((p.n - 1) + (1 % p.n)) % p.n = 0 % p.n
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      Nat.sub_add_cancel hp.1, Nat.mod_self, Nat.zero_mod]
  have hmat : (A (Move.b.step p) t k : Matrix (Fin p.n) (Fin p.n) ℂ) = M.submatrix id (finRotate p.n).symm := by
    change (Matrix.of (fun r c : Fin p.n => entry (Move.b.step p) t k r c)) = M.submatrix id (finRotate p.n).symm
    ext r c
    by_cases hc : c = 0
    · subst c
      change entry (Move.b.step p) t k r 0 = M r ((finRotate p.n).symm 0)
      rw [hrot0]
      exact (Matrix.updateCol_self (M := A p t k) (j := lastIndex p hp) (c := u) (i := r)).symm
    · have hr := coe_finRotate_symm_of_ne_zero (n := p.n) hc
      have hc0 : 0 < c.val := by
        apply Nat.pos_of_ne_zero
        intro he
        exact hc (Fin.ext he)
      have hne : (finRotate p.n).symm c ≠ lastIndex p hp := by
        intro he
        have hv := congrArg Fin.val he
        dsimp only [lastIndex] at hv
        have hn := c.isLt
        omega
      change entry (Move.b.step p) t k r c = ((A p t k).updateCol (lastIndex p hp) u) r ((finRotate p.n).symm c)
      rw [Matrix.updateCol_ne hne]
      change entry (Move.b.step p) t k r c = entry p t k r ((finRotate p.n).symm c).val
      have he : c.val = ((finRotate p.n).symm c).val + 1 := by omega
      rw [he]
      exact entry_b_identity p t k r _
  have hd : ‖D (Move.b.step p) t k‖ = ‖M.det‖ := by
    have hh := congrArg (fun N : Matrix (Fin p.n) (Fin p.n) ℂ => ‖N.det‖) hmat
    exact hh.trans (norm_det_permute_columns M (finRotate p.n).symm)
  calc
    _ = ‖M.det‖ := hd
    _ = _ := by
      change ‖((A p t k).updateCol (lastIndex p hp) u).det‖ =
        ‖(A p t k).det‖ * ‖((A p t k)⁻¹ *ᵥ u) (lastIndex p hp)‖
      rw [determinant_update_column _ hD, norm_mul]

#print axioms determinant_b_norm_identity
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step



