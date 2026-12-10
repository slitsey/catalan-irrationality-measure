module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDigitImage
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaColumnPolynomial
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaToothWindows

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Matrix Finset OAI.InternalCatalan CatalanMeasure.Parametric
  CatalanCore.Uniform.Content.Generic.HOL
open scoped fwdDiff

noncomputable section

def betaToothPair (H p j : ℕ) [Fact p.Prime] (F G : (ZMod p)[X]) : ZMod p :=
  (∑ u ∈ range (H+1), F.coeff (u*p+j%p) *
    palindromicRatResidue p (momentRatSigned ((u : ℤ)-1) (j/p))) -
    (3/2 : ZMod p)*∑ u ∈ range H, G.coeff (u*p+j%p) *
      palindromicRatResidue p (zetaRat u (j/p))

theorem betaToothPair_rowSum (P : Parameters) {p : ℕ} [Fact p.Prime] (j : ℕ)
    (c : Fin (P.n 1) → ZMod p) :
    betaToothPair (P.H 1) p j
      (∑ r, C (c r)*betaRowF P 1 p r) (∑ r, C (c r)*betaRowG P 1 p r) =
      ∑ r, c r*betaToothDigit P p r j := by
  simp_rw [betaToothDigit_pair P (Fin.isLt _)]
  unfold betaToothPair
  simp only [finsetSum_coeff, coeff_C_mul, sum_mul, mul_sub, sum_sub_distrib]
  simp only [sum_comm (s := range (P.H 1+1)) (t := Finset.univ),
    sum_comm (s := range (P.H 1)) (t := Finset.univ),
    Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro u _
    ring
  · apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro u _
    ring

/-- The kernel of the actual first digit is the column difference
condition on the two row polynomials. -/
theorem betaDigitKernel_filter_iff (S : BetaScheme) (N p : ℕ) [Fact p.Prime]
    (c : Fin ((betaParametersAt S N).n 1) → ZMod p) :
    let P := betaParametersAt S N
    let F := ∑ r, C (c r)*betaRowF P 1 p r
    let G := ∑ r, C (c r)*betaRowG P 1 p r
    c ∈ LinearMap.ker (betaDigitMatrix S N p)ᵀ.mulVecLin ↔
      ∀ k < P.n 1, ∑ t ∈ range (P.q 1+1),
        (-1 : ZMod p)^t * (P.q 1).choose t * betaToothPair (P.H 1) p (P.b 1+k+t) F G = 0 := by
  dsimp only
  rw [LinearMap.mem_ker, funext_iff]
  have he (k : Fin ((betaParametersAt S N).n 1)) :
      ((betaDigitMatrix S N p)ᵀ.mulVecLin c) k =
        ∑ t ∈ range ((betaParametersAt S N).q 1+1),
          (-1 : ZMod p)^t * ((betaParametersAt S N).q 1).choose t *
            betaToothPair ((betaParametersAt S N).H 1) p ((betaParametersAt S N).b 1+k+t)
              (∑ r, C (c r)*betaRowF (betaParametersAt S N) 1 p r)
              (∑ r, C (c r)*betaRowG (betaParametersAt S N) 1 p r) := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      betaDigitMatrix, Matrix.of_apply, betaToothPair_rowSum, sum_mul, mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro v hv
    apply sum_congr rfl
    intro r _
    ring
  simp only [he, Pi.zero_apply]
  constructor
  · intro h k hk
    exact h ⟨k,hk⟩
  · intro h k
    exact h k k.isLt

theorem betaColumnPolynomial_iff {p : ℕ} [hp : Fact p.Prime] (f : ℕ → ZMod p)
    (b n q : ℕ) (hp₂ : p ≠ 2) :
    (∀ j < n, ∑ i ∈ range (q+1), (-1 : ZMod p)^i * (q.choose i : ZMod p) * f (b+j+i) = 0) ↔
      ∃ P : (ZMod p)[X], P.degree < (q % p : ℕ) ∧
        ∀ i < n + q % p, (Δ_[p]^[q/p] f) (b+i) = P.eval ((b+i : ℕ) : ZMod p) := by
  refine ⟨betaColumnPolynomial_exists f b n q hp₂,?_⟩
  rintro ⟨F,hF,he⟩ j hj
  let m := q%p
  let g := Δ_[p]^[q/p] f
  rw [betaFilter_forwardDiff f q (b+j), betaForwardDiff_split hp₂]
  change (-1 : ZMod p)^q * Δ_[(1 : ℕ)]^[m] g (b+j) = 0
  have hZ : Δ_[(1 : ZMod p)]^[m] F.eval = 0 := by
    by_cases h₀ : F = 0
    · subst F
      funext z
      simp [fwdDiff_iter_eq_sum_shift]
    · apply Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
      rwa [Polynomial.degree_eq_natDegree h₀, Nat.cast_lt] at hF
  have hZ' := congrFun hZ ((b+j : ℕ) : ZMod p)
  rw [fwdDiff_iter_eq_sum_shift] at hZ' ⊢
  have he' (i : ℕ) (hi : i < n+m) : g (b+i) = F.eval ((b+i : ℕ) : ZMod p) := he i hi
  have hsum : (∑ k ∈ range (m+1), ((-1 : ℤ)^(m-k)*m.choose k) • g (b+j+k • (1 : ℕ))) =
      ∑ k ∈ range (m+1), ((-1 : ℤ)^(m-k)*m.choose k) •
        F.eval (((b+j : ℕ) : ZMod p)+k • (1 : ZMod p)) := by
    apply sum_congr rfl
    intro k hk
    simp only [nsmul_eq_mul, mul_one, Nat.cast_id]
    rw [add_assoc, he' (j+k) (by have := mem_range.mp hk; omega)]
    push_cast
    ring
  rw [hsum]
  simpa using congrArg ((-1 : ZMod p)^q * ·) hZ'

end

end CatalanCore.Uniform.Content.Generic.UR
