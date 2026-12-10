module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Data
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.Average
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open scoped BigOperators
open Polynomial Finset

/-- Explicit interpolation bound. Only a separated set of nodes is needed;
its factorial-free size is exp(O(m log m)) for spacing comparable to 1/m. -/
theorem polynomial_eval_le_nodes (p : Polynomial ℂ) {m : ℕ} (hdeg : p.natDegree ≤ m)
    (v : Fin (m + 1) → ℂ) {δ B V : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖v i - v j‖)
    (hv : ∀ i, ‖v i‖ ≤ B) (hp : ∀ i, ‖p.eval (v i)‖ ≤ V) (z : ℂ) :
    ‖p.eval z‖ ≤ ((m + 1 : ℕ) : ℝ) * V * ((‖z‖ + B) / δ) ^ m := by
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have hh := hsep i j hne
    rw [hij, sub_self, norm_zero] at hh
    linarith
  have hd : p.degree < ((Finset.univ : Finset (Fin (m + 1))).card : WithBot ℕ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have hb (i : Fin (m + 1)) :
      ‖(Lagrange.basis Finset.univ v i).eval z‖ ≤ ((‖z‖ + B) / δ) ^ m := by
    rw [Lagrange.basis, Polynomial.eval_prod, norm_prod]
    calc
      _ ≤ ∏ j ∈ Finset.univ.erase i, ((‖z‖ + B) / δ) := by
        apply Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
        intro j hj
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hsep' := hsep i j hji
        simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X, norm_mul, norm_inv]
        rw [mul_comm, ← div_eq_mul_inv]
        exact (div_le_div_of_nonneg_right ((norm_sub_le z (v j)).trans (add_le_add (le_refl ‖z‖) (hv j)))
          (norm_nonneg _)).trans (div_le_div_of_nonneg_left (add_nonneg (norm_nonneg _) hB) hδ hsep')
      _ = _ := by simp [div_pow]
  have he := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin (m + 1)))) hinj.injOn hd
  have hval := congrArg (Polynomial.eval z) he
  rw [hval]
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  calc
    _ ≤ ∑ i : Fin (m + 1), ‖p.eval (v i) * (Lagrange.basis Finset.univ v i).eval z‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (m + 1), V * ((‖z‖ + B) / δ) ^ m := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (hp i) (hb i) (norm_nonneg _) hV
    _ = _ := by simp [mul_assoc]

end CatalanCore.Uniform.Decay.Machine.Lowner

