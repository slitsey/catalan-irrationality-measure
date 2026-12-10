module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.ColumnDeterminant
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Border

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open Matrix

noncomputable def columnExtension {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    Matrix (Fin n) (Fin (n+1)) ℂ :=
  Matrix.of (fun r => (Fin.snoc (M r) (u r) : Fin (n+1) → ℂ))

noncomputable def borderWithOnes {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of (Fin.snoc (fun r : Fin n => columnExtension M u r)
    (fun _ : Fin (n+1) => (1 : ℂ)) : Fin (n+1) → Fin (n+1) → ℂ)

theorem norm_det_column_differences {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    ‖(Matrix.of (fun r c : Fin n => M r c - columnExtension M u r c.succ)).det‖ =
      ‖(borderWithOnes M u).det‖ := by
  let K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    borderWithOnes M u
  let L : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := K.submatrix id Fin.revPerm
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    Matrix.of (fun i => Fin.cons (L i 0) (fun j : Fin n => L i j.succ - L i j.castSucc))
  let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun r c => M r c - columnExtension M u r c.succ)
  have hLB : L.det = B.det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => (1 : ℂ))
    · intro i
      change L i 0 = (Fin.cons (L i 0) (fun j : Fin n => L i j.succ - L i j.castSucc) : Fin (n+1) → ℂ) 0
      rw [Fin.cons_zero]
    · intro i j
      change L i j.succ = (Fin.cons (L i 0) (fun j : Fin n => L i j.succ - L i j.castSucc) : Fin (n+1) → ℂ) j.succ + 1 * L i j.castSucc
      rw [Fin.cons_succ]
      ring
  have hb (j : Fin (n+1)) : B (Fin.last n) j = (Pi.single 0 1 : Fin (n+1) → ℂ) j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [B, L, K, borderWithOnes, columnExtension, Matrix.of_apply]
    · simp [B, L, K, borderWithOnes, columnExtension, Matrix.of_apply]
  have hminor : B.submatrix (Fin.last n).succAbove (0 : Fin (n+1)).succAbove = Q.submatrix id Fin.revPerm := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
    change (Fin.cons (L i.castSucc 0) (fun j : Fin n => L i.castSucc j.succ - L i.castSucc j.castSucc) : Fin (n+1) → ℂ) j.succ = Q i j.rev
    simp only [Fin.cons_succ]
    simp [L, K, Q, borderWithOnes, columnExtension, Matrix.of_apply, Fin.rev_succ, Fin.rev_castSucc]
  have hd : B.det = (-1 : ℂ)^n * (Q.submatrix id Fin.revPerm).det := by
    have hh := Matrix.det_succ_row B (Fin.last n)
    have hsum : (∑ j : Fin (n+1), (-1 : ℂ)^((Fin.last n).val + j.val) *
        B (Fin.last n) j * (B.submatrix (Fin.last n).succAbove j.succAbove).det) =
        (-1 : ℂ)^n * (Q.submatrix id Fin.revPerm).det := by
      rw [Finset.sum_eq_single (0 : Fin (n+1))]
      · rw [hb, Pi.single_eq_same, hminor]
        simp
      · intro j hj hj0
        rw [hb, Pi.single_eq_of_ne hj0]
        simp
      · intro h
        exact False.elim (h (Finset.mem_univ 0))
    exact hh.trans hsum
  have hB : ‖B.det‖ = ‖Q.det‖ := by
    rw [hd, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_det_permute_columns]
  calc
    ‖Q.det‖ = ‖B.det‖ := hB.symm
    _ = ‖L.det‖ := congrArg norm hLB.symm
    _ = ‖K.det‖ := norm_det_permute_columns K Fin.revPerm

theorem norm_det_column_differences_ratio {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.det ≠ 0) (u : Fin n → ℂ) :
    ‖(Matrix.of (fun r c : Fin n => M r c - columnExtension M u r c.succ)).det‖ =
      ‖M.det‖ * ‖1 - dotProduct (fun _ : Fin n => (1 : ℂ)) (M⁻¹ *ᵥ u)‖ := by
  let K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    borderWithOnes M u
  have hmat : K.submatrix (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n+1)) finSumFinEquiv =
      fromBlocks M (Matrix.of (fun r (_ : Fin 1) => u r)) (Matrix.of (fun (_ : Fin 1) _ => (1 : ℂ)))
        (Matrix.of (fun (_ _ : Fin 1) => (1 : ℂ))) := by
    ext r c
    rcases r with r | r <;> rcases c with c | c
    · change borderWithOnes M u r.castSucc c.castSucc = M r c
      simp [borderWithOnes, columnExtension, Matrix.of_apply]
    · fin_cases c
      change borderWithOnes M u r.castSucc (Fin.last n) = u r
      simp [borderWithOnes, columnExtension, Matrix.of_apply]
    · fin_cases r
      change borderWithOnes M u (Fin.last n) c.castSucc = 1
      simp [borderWithOnes, columnExtension, Matrix.of_apply]
    · fin_cases r
      fin_cases c
      change borderWithOnes M u (Fin.last n) (Fin.last n) = 1
      simp [borderWithOnes, columnExtension, Matrix.of_apply]
  have he := Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n+1)) K
  have hd := congrArg (fun N : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ => N.det) hmat
  have hK : K.det = M.det * (1 - dotProduct (fun _ : Fin n => (1 : ℂ)) (M⁻¹ *ᵥ u)) := by
    calc
      _ = _ := he.symm
      _ = _ := hd
      _ = _ := determinant_border M hM u (fun _ => 1) 1
  rw [norm_det_column_differences]
  change ‖K.det‖ = _
  rw [hK, norm_mul]

theorem determinant_q_norm_identity {p : Tuple} (hp : p.Adm) (hm : (Move.q.step p).Adm)
    {t k : ℂ} (hD : D p t k ≠ 0) :
    ‖D (Move.q.step p) t k‖ = ‖D p t k‖ *
      ‖1 - dotProduct (fun _ : Fin p.n => (1 : ℂ))
        ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => entry p t k r p.n))‖ := by
  have hext (r : Fin p.n) (i : Fin (p.n+1)) :
      columnExtension (A p t k) (fun r : Fin p.n => entry p t k r p.n) r i = entry p t k r i.val := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [columnExtension]
    · simp only [columnExtension, Matrix.of_apply, Fin.snoc_castSucc]
      rfl
  have hmat : A (Move.q.step p) t k = Matrix.of (fun r c : Fin p.n =>
      (A p t k) r c - columnExtension (A p t k) (fun r : Fin p.n => entry p t k r p.n) r c.succ) := by
    change (Matrix.of (fun r c : Fin p.n => entry (Move.q.step p) t k r c)) = _
    ext r c
    change entry (Move.q.step p) t k r c = entry p t k r c -
      columnExtension (A p t k) (fun r : Fin p.n => entry p t k r p.n) r c.succ
    rw [hext]
    exact entry_q_identity hp hm t k r c (Nat.le_of_lt r.isLt)
  have hd := congrArg (fun N : Matrix (Fin p.n) (Fin p.n) ℂ => ‖N.det‖) hmat
  exact hd.trans (norm_det_column_differences_ratio (A p t k) hD _)

#print axioms determinant_q_norm_identity
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step



