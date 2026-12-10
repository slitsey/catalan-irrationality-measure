module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

open scoped BigOperators
open Finset Polynomial

/-- Interpolation estimate at separated nodes in the unit disc. -/
theorem interpolation_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℂ) (η H : ℝ) (hη : 0 < η) (hH : 0 ≤ H)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → η ≤ ‖v i - v j‖)
    (p : Polynomial ℂ) (hp : p.degree < s.card) (hb : ∀ i ∈ s, ‖p.eval (v i)‖ ≤ H)
    (x : ℂ) :
    ‖p.eval x‖ ≤ s.card * H * ((‖x‖ + 1) / η) ^ (s.card - 1) := by
  have hinj : Set.InjOn v s := by
    intro i hi j hj hij
    by_contra hne
    have := hsep i hi j hj hne
    rw [hij, sub_self, norm_zero] at this
    linarith
  have hB : 0 ≤ (‖x‖ + 1) / η := by positivity
  have hdiv (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s.erase i) :
      ‖(Lagrange.basisDivisor (v i) (v j)).eval x‖ ≤ (‖x‖ + 1) / η := by
    have hji := (mem_erase.mp hj).1
    have hjs := (mem_erase.mp hj).2
    have hs := hsep i hi j hjs (Ne.symm hji)
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, norm_mul, norm_inv]
    calc
      ‖v i - v j‖⁻¹ * ‖x - v j‖ ≤ η⁻¹ * (‖x‖ + 1) := by
        apply mul_le_mul
        · exact inv_anti₀ hη hs
        · exact (norm_sub_le _ _).trans (add_le_add_right (hv j hjs) _)
        · exact norm_nonneg _
        · positivity
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hbas (i : ι) (hi : i ∈ s) :
      ‖(Lagrange.basis s v i).eval x‖ ≤ ((‖x‖ + 1) / η) ^ (s.card - 1) := by
    simp only [Lagrange.basis, eval_prod, norm_prod]
    calc
      (∏ j ∈ s.erase i, ‖(Lagrange.basisDivisor (v i) (v j)).eval x‖) ≤
          ∏ _j ∈ s.erase i, (‖x‖ + 1) / η :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j hj => hdiv i hi j hj)
      _ = _ := by simp only [prod_const, card_erase_of_mem hi]
  have heq := Lagrange.eq_interpolate hinj hp
  calc
    ‖p.eval x‖ = ‖∑ i ∈ s, p.eval (v i) * (Lagrange.basis s v i).eval x‖ := by
      conv_lhs => rw [heq]
      simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
    _ ≤ ∑ i ∈ s, ‖p.eval (v i) * (Lagrange.basis s v i).eval x‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, H * ((‖x‖ + 1) / η) ^ (s.card - 1) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul (hb i hi) (hbas i hi) (norm_nonneg _) hH
    _ = _ := by simp; ring

end CatalanCore.Uniform.Decay.Machine.RH.Hard


