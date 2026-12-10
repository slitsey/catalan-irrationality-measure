module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Det

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MvPolynomial

/-- Degree in one variable of a determinant with entries of degree at most one. -/
theorem degreeOf_det_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial (Fin 3) ℂ)) (i : Fin 3)
    (hM : ∀ r c, (M r c).degreeOf i ≤ 1) :
    M.det.degreeOf i ≤ Fintype.card ι := by
  rw [Matrix.det_apply']
  apply (degreeOf_sum_le i Finset.univ _).trans
  apply Finset.sup_le
  intro σ _
  have hs : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 3) ℂ)) =
      C ((Equiv.Perm.sign σ : ℤ) : ℂ) := by simp
  rw [hs]
  apply (degreeOf_C_mul_le _ i _).trans
  apply (degreeOf_prod_le i Finset.univ _).trans
  calc
    (∑ r : ι, (M (σ r) r).degreeOf i) ≤ ∑ _r : ι, (1 : ℕ) :=
      Finset.sum_le_sum (fun r _ => hM (σ r) r)
    _ = _ := by simp

/-- Determinants of affine entries have the required separate degree bounds. -/
theorem affine_pencil_polynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c l : Matrix ι ι ℂ) :
    ∃ p : MvPolynomial (Fin 3) ℂ, (∀ i, p.degreeOf i ≤ Fintype.card ι) ∧
      ∀ t k d, MvPolynomial.eval ![t, k, d] p =
        (a + t • b + (t * k) • c + d • l).det := by
  let M : Matrix ι ι (MvPolynomial (Fin 3) ℂ) := fun r s =>
    C (a r s) + X 0 * C (b r s) + (X 0 * X 1) * C (c r s) + X 2 * C (l r s)
  have hx (j i : Fin 3) : (X j : MvPolynomial (Fin 3) ℂ).degreeOf i ≤ 1 := by
    rw [degreeOf_X]
    split <;> omega
  have hxx (i : Fin 3) : (X 0 * X 1 : MvPolynomial (Fin 3) ℂ).degreeOf i ≤ 1 := by
    apply (degreeOf_mul_le i _ _).trans
    fin_cases i <;> norm_num [degreeOf_X]
  refine ⟨M.det, ?_, ?_⟩
  · intro i
    apply degreeOf_det_le_card M i
    intro r s
    apply (degreeOf_add_le i _ _).trans
    apply max_le
    · apply (degreeOf_add_le i _ _).trans
      apply max_le
      · apply (degreeOf_add_le i _ _).trans
        apply max_le
        · simp [degreeOf_C]
        · exact (degreeOf_mul_C_le _ i _).trans (hx 0 i)
      · exact (degreeOf_mul_C_le _ i _).trans (hxx i)
    · exact (degreeOf_mul_C_le _ i _).trans (hx 2 i)
  · intro t k d
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext r s
    change MvPolynomial.eval ![t, k, d] (M r s) = a r s + t * b r s + t * k * c r s + d * l r s
    simp [M]

end CatalanCore.Uniform.Decay.Machine.RH.Beta



