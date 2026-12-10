module

public import CatalanCore.Uniform.Root.G239.Curve.IntegerSystemSound

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open scoped Matrix

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Machine.SolveAux.Period

/-- Interpret already-proved scalar bounds without running a rational checker
on the numerical data. -/
theorem defectCheck_of_bounds {n : ℕ} (C : KrawczykCert n) (defect : Fin n → RatInterval)
    (hinv : C.leftInverse * C.preconditioner = 1)
    (hq0 : 0 ≤ C.contraction) (hq1 : C.contraction < 1)
    (hrows : ∀ i, 0 < C.radius i ∧ C.rowBound i ≤ C.contraction ∧
      (defect i).magnitude / C.radius i + C.rowBound i < 1) :
    defectCheck C defect = true := by
  simp only [defectCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies]
  refine ⟨⟨?_,⟨hq0,hq1⟩⟩,hrows⟩
  intro i j
  have he := congrFun (congrFun hinv i) j
  simpa only [Matrix.mul_apply, Matrix.one_apply] using he

theorem inverse_of_integer_identity {n : ℕ}
    (A B : Fin n → Fin n → ℤ) (S den : ℤ) (hS : S ≠ 0) (hden : den ≠ 0)
    (hBA : ∀ i j, (∑ k, B i k*A k j) = if i=j then den else 0) :
    Matrix.of (fun i j => (S : ℚ)*(B i j : ℚ)/(den : ℚ)) *
      Matrix.of (fun i j => (A i j : ℚ)/(S : ℚ)) = (1 : Matrix (Fin n) (Fin n) ℚ) := by
  have hs : (S : ℚ) ≠ 0 := by exact_mod_cast hS
  have hd : (den : ℚ) ≠ 0 := by exact_mod_cast hden
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have ht : ∀ k, ((S : ℚ)*(B i k : ℚ)/(den : ℚ))*((A k j : ℚ)/(S : ℚ)) =
      ((B i k : ℚ)*(A k j : ℚ))/(den : ℚ) := by
    intro k
    field_simp
    <;> ring
  simp_rw [ht]
  rw [← Finset.sum_div]
  have he : (∑ k, (B i k : ℚ)*(A k j : ℚ)) = if i=j then (den : ℚ) else 0 := by
    exact_mod_cast hBA i j
  rw [he]
  by_cases hij : i=j <;> simp [hij,hd]

#print axioms defectCheck_of_bounds
#print axioms inverse_of_integer_identity

end CatalanCore.Uniform.Root.G239.Curve
