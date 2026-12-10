module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaColumnJets
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Polynomial
open scoped fwdDiff

section

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def betaBinomialPolynomial (p : ℕ) [Fact p.Prime] (k : ℕ) : (ZMod p)[X] :=
  C ((k.factorial : ZMod p)⁻¹) * descPochhammer (ZMod p) k

theorem betaBinomialPolynomial_degree (k : ℕ) :
    (betaBinomialPolynomial p k).degree ≤ k := by
  unfold betaBinomialPolynomial
  refine (degree_mul_le _ _).trans ?_
  have h₁ : (C ((k.factorial : ZMod p)⁻¹) : (ZMod p)[X]).degree ≤ 0 := degree_C_le
  have h₂ : (descPochhammer (ZMod p) k).degree ≤ k := by
    exact degree_le_natDegree.trans (by simp [descPochhammer_natDegree])
  simpa using add_le_add h₁ h₂

theorem betaBinomialPolynomial_eval (i k : ℕ) (hk : k < p) :
    (betaBinomialPolynomial p k).eval (i : ZMod p) = (i.choose k : ZMod p) := by
  have hn : (k.factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
    exact not_le_of_gt hk
  rw [betaBinomialPolynomial, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

noncomputable def betaNewtonPolynomial (f : ℕ → ZMod p) (b m : ℕ) : (ZMod p)[X] :=
  taylor (-(b : ZMod p)) (∑ k ∈ range m,
    C ((Δ_[(1 : ℕ)]^[k] f) b) * betaBinomialPolynomial p k)

theorem betaNewtonPolynomial_degree (f : ℕ → ZMod p) (b m : ℕ) :
    (betaNewtonPolynomial f b m).degree < m := by
  unfold betaNewtonPolynomial
  rw [Polynomial.degree_taylor]
  apply Polynomial.mem_degreeLT.mp
  apply Submodule.sum_mem
  intro k hk
  apply Polynomial.mem_degreeLT.mpr
  have h₁ : (C ((Δ_[(1 : ℕ)]^[k] f) b)).degree ≤ 0 := degree_C_le
  have h₂ := betaBinomialPolynomial_degree (p := p) k
  have hk' : (k : WithBot ℕ) < m := by exact_mod_cast mem_range.mp hk
  have h := (degree_mul_le _ _).trans (add_le_add h₁ h₂)
  exact h.trans_lt (by simpa using hk')

theorem betaNewtonPolynomial_eval (f : ℕ → ZMod p) (b m : ℕ) (hm : m ≤ p) (i : ℕ) :
    (betaNewtonPolynomial f b m).eval ((b+i : ℕ) : ZMod p) =
      ∑ k ∈ range m, (i.choose k : ZMod p) * (Δ_[(1 : ℕ)]^[k] f) b := by
  unfold betaNewtonPolynomial
  rw [Polynomial.taylor_apply, eval_comp]
  simp only [eval_add, eval_X, eval_C, Nat.cast_add]
  have he : (b : ZMod p) + i + -(b : ZMod p) = i := by ring
  rw [he, eval_finsetSum]
  apply sum_congr rfl
  intro k hk
  rw [eval_mul, eval_C, betaBinomialPolynomial_eval _ _ ((mem_range.mp hk).trans_le hm), mul_comm]

/-- The pointwise column conditions left after carrying full teeth
are polynomial values of degree less than the least digit of `q`. -/
theorem betaColumnPolynomial_exists (f : ℕ → ZMod p) (b n q : ℕ) (hp₂ : p ≠ 2)
    (h : ∀ j < n, ∑ i ∈ range (q+1), (-1 : ZMod p)^i * (q.choose i : ZMod p) *
      f (b+j+i) = 0) :
    ∃ P : (ZMod p)[X], P.degree < (q % p : ℕ) ∧
      ∀ i < n + q % p, (Δ_[p]^[q/p] f) (b+i) = P.eval ((b+i : ℕ) : ZMod p) := by
  let g := Δ_[p]^[q/p] f
  have hz (j : ℕ) (hj : j < n) : (Δ_[(1 : ℕ)]^[q % p] g) (b+j) = 0 := by
    have hh := h j hj
    rw [betaFilter_forwardDiff f q (b+j), betaForwardDiff_split hp₂] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  refine ⟨betaNewtonPolynomial g b (q % p), betaNewtonPolynomial_degree g b _, fun i hi => ?_⟩
  rw [betaNewtonPolynomial_eval g b _ (Nat.mod_lt _ hp.out.pos).le]
  exact betaNewton_window g b (q % p) n hz hi

end

end CatalanCore.Uniform.Content.Generic.UR
