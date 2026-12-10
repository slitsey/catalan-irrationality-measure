module

public import CatalanCore.Uniform.Decay.Machine.RH.Hard.Coordinate

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

/-- Freeze the second and third variables. -/
theorem polynomial_in_t (p : MvPolynomial (Fin 3) ℂ) (k d : ℂ) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ p.degreeOf 0 ∧
      ∀ t, q.eval t = MvPolynomial.eval ![t, k, d] p := by
  obtain ⟨q, hq, he⟩ := exists_coordinate_polynomial p ![0, k, d] 0
  refine ⟨q, hq, ?_⟩
  intro t
  simpa only [Matrix.vecCons, Fin.update_cons_zero] using he t

/-- Freeze the first and third variables. -/
theorem polynomial_in_k (p : MvPolynomial (Fin 3) ℂ) (t d : ℂ) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ p.degreeOf 1 ∧
      ∀ k, q.eval k = MvPolynomial.eval ![t, k, d] p := by
  obtain ⟨q, hq, he⟩ := exists_coordinate_polynomial p ![t, 0, d] 1
  refine ⟨q, hq, ?_⟩
  intro k
  have hu : Function.update ![t, 0, d] (1 : Fin 3) k = ![t, k, d] := by
    change Function.update (Fin.cons t ![0, d] : Fin 3 → ℂ) (Fin.succ 0) k = _
    rw [← Fin.cons_update]
    simp only [Matrix.vecCons, Fin.update_cons_zero]
  simpa only [hu] using he k

/-- Freeze the first and second variables. -/
theorem polynomial_in_d (p : MvPolynomial (Fin 3) ℂ) (t k : ℂ) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ p.degreeOf 2 ∧
      ∀ d, q.eval d = MvPolynomial.eval ![t, k, d] p := by
  obtain ⟨q, hq, he⟩ := exists_coordinate_polynomial p ![t, k, 0] 2
  refine ⟨q, hq, ?_⟩
  intro d
  have hu : Function.update ![t, k, 0] (2 : Fin 3) d = ![t, k, d] := by
    change Function.update (Fin.cons t ![k, 0] : Fin 3 → ℂ) (Fin.succ 1) d = _
    rw [← Fin.cons_update]
    change (Fin.cons t (Function.update (Fin.cons k ![0] : Fin 2 → ℂ) (Fin.succ 0) d) : Fin 3 → ℂ) = _
    rw [← Fin.cons_update]
    simp only [Matrix.vecCons, Fin.update_cons_zero]
  simpa only [hu] using he d

end CatalanCore.Uniform.Decay.Machine.RH.Hard


