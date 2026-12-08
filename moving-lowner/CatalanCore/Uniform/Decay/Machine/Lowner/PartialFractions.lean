module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Presentation
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Polynomial
open scoped BigOperators

private noncomputable def pfNumerator (s : Finset ℂ) (n : ℂ → ℕ)
    (q : Polynomial ℂ) (c : ℂ → ℕ → ℂ) : Polynomial ℂ :=
  q * (∏ a ∈ s, (X - C a) ^ n a) +
    ∑ a ∈ s, ∑ j : Fin (n a), C (c a j) * (X - C a) ^ j.val *
      ∏ b ∈ s.erase a, (X - C b) ^ n b

private theorem pfNumerator_eval (s : Finset ℂ) (n : ℂ → ℕ)
    (q : Polynomial ℂ) (c : ℂ → ℕ → ℂ) (z : ℂ) (hz : ∀ a ∈ s, z ≠ a) :
    (pfNumerator s n q c).eval z =
      (q.eval z + ∑ a ∈ s, ∑ j : Fin (n a), c a j / (z - a) ^ (n a - j.val)) *
        ∏ a ∈ s, (z - a) ^ n a := by
  classical
  simp only [pfNumerator, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum]
  rw [add_mul, Finset.sum_mul]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a ha => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_prod_erase s (fun b => (z - b) ^ n b) ha]
  exact pf_term_aux (z - a) (c a j) (∏ b ∈ s.erase a, (z - b) ^ n b)
    (n a) j.val j.isLt.le (sub_ne_zero.mpr (hz a ha))

/-- Uniqueness of complex partial fractions from equality away from their
finite pole set. This reuses Mathlib's polynomial partial-fraction uniqueness. -/
theorem partialFractions_unique (s : Finset ℂ) (n : ℂ → ℕ)
    (q₁ q₂ : Polynomial ℂ) (c₁ c₂ : ℂ → ℕ → ℂ)
    (heq : ∀ z : ℂ, (∀ a ∈ s, z ≠ a) →
      q₁.eval z + (∑ a ∈ s, ∑ j : Fin (n a), c₁ a j / (z - a) ^ (n a - j.val)) =
      q₂.eval z + (∑ a ∈ s, ∑ j : Fin (n a), c₂ a j / (z - a) ^ (n a - j.val))) :
    q₁ = q₂ ∧ ∀ a ∈ s, ∀ j < n a, c₁ a j = c₂ a j := by
  classical
  have hpoly : pfNumerator s n q₁ c₁ = pfNumerator s n q₂ c₂ := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine s.finite_toSet.infinite_compl.mono ?_
    intro z hz
    have hz' : ∀ a ∈ s, z ≠ a := by intro a ha hza; exact hz (hza ▸ ha)
    change (pfNumerator s n q₁ c₁).eval z = (pfNumerator s n q₂ c₂).eval z
    rw [pfNumerator_eval s n q₁ c₁ z hz', pfNumerator_eval s n q₂ c₂ z hz', heq z hz']
  have hdegree (c : ℂ → ℕ → ℂ) (a : ℂ) (ha : a ∈ s) (j : Fin (n a)) :
      (C (c a j) : Polynomial ℂ).degree < (X - C a : Polynomial ℂ).degree := by
    exact Polynomial.degree_C_le.trans_lt (by rw [Polynomial.degree_X_sub_C]; norm_num)
  obtain ⟨hq, hc⟩ := Polynomial.quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique
    (s := s) (g := fun a => (X - C a : Polynomial ℂ)) (n := n)
    (fun a _ => Polynomial.monic_X_sub_C a)
    (fun a _ b _ hab => Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))) (hdegree c₁) (hdegree c₂) hpoly
  refine ⟨hq, fun a ha j hj => ?_⟩
  have hh := congrFun (hc a ha) (⟨j, hj⟩ : Fin (n a))
  simpa using congrArg (fun p : Polynomial ℂ => p.coeff 0) hh

end CatalanCore.Uniform.Decay.Machine.Lowner

