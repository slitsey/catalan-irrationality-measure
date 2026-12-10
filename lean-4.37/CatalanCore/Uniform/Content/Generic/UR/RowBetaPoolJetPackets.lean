module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaActualKernel
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaColumnPolynomial

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Finset CatalanMeasure.Parametric

section

variable {p : ℕ} [Fact p.Prime]

/-- A vanishing packet of monomial moments also annihilates every
binomial polynomial of degree below its length. -/
theorem betaPoolBinomialMoment {d : ℕ} (f : Fin p → ZMod p)
    (h : ∀ t : Fin d, ∑ s : Fin p, (s.val : ZMod p)^t.val * f s = 0)
    (j : Fin p) (hj : j.val < d) :
    ∑ s : Fin p, (s.val.choose j.val : ZMod p) * f s = 0 := by
  let Q := betaBinomialPolynomial p j.val
  have hQ : Q.natDegree < d := by
    exact (natDegree_le_of_degree_le (betaBinomialPolynomial_degree (p := p) j.val)).trans_lt hj
  have he (s : Fin p) : (s.val.choose j.val : ZMod p) =
      ∑ t : Fin d, Q.coeff t.val * (s.val : ZMod p)^t.val := by
    rw [← betaBinomialPolynomial_eval (p := p) s.val j.val j.isLt]
    change Q.eval _ = ∑ t : Fin d, (fun k : ℕ => Q.coeff k * (s.val : ZMod p)^k) t.val
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => Q.coeff k * (s.val : ZMod p)^k), eval_eq_sum_range' hQ]
  simp only [he, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h, mul_zero, sum_const_zero]

/-- The sign in the minus packet transfers from the residue to the
actual Taylor coefficient without changing its vanishing. -/
theorem betaPoolMinusMoment {d : ℕ} (f : Fin p → ZMod p)
    (h : ∀ t : Fin d, ∑ s : Fin p, (s.val : ZMod p)^t.val *
      ((-1 : ZMod p)^s.val * f s) = 0)
    (j : Fin p) (hj : j.val < d) :
    ∑ s : Fin p, (s.val.choose j.val : ZMod p) * (-1 : ZMod p)^(s.val-j.val) * f s = 0 := by
  have hh := betaPoolBinomialMoment _ h j hj
  have he (s : Fin p) : (s.val.choose j.val : ZMod p) * (-1 : ZMod p)^(s.val-j.val) * f s =
      (-1 : ZMod p)^j.val * ((s.val.choose j.val : ZMod p) * ((-1 : ZMod p)^s.val * f s)) := by
    by_cases hs : j.val ≤ s.val
    · have hpow : (-1 : ZMod p)^s.val =
          (-1 : ZMod p)^j.val * (-1 : ZMod p)^(s.val-j.val) :=
        (congrArg (fun n : ℕ => (-1 : ZMod p)^n) (show s.val = j.val+(s.val-j.val) by omega)).trans
          (pow_add _ _ _)
      have h₂ : (-1 : ZMod p)^j.val * (-1 : ZMod p)^j.val = 1 := by
        rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      rw [hpow]
      symm
      calc
        _ = ((-1 : ZMod p)^j.val * (-1 : ZMod p)^j.val) *
            ((s.val.choose j.val : ZMod p) * (-1 : ZMod p)^(s.val-j.val) * f s) := by ring
        _ = _ := by rw [h₂, one_mul]
    · simp [Nat.choose_eq_zero_of_lt (by omega : s.val < j.val)]
  simp only [he, ← Finset.mul_sum, hh, mul_zero]

/-- The four global coefficient packets have unsigned moments at the
first three nodes and residue-signed moments at the last node. -/
theorem betaPoolPacketMoments (P : Parameters)
    (v : (Fin p × BetaPoolCoordinate P p) → ZMod p)
    (hv : v ∈ (betaActualJetMatrix P p).mulVecLin.ker) (i : Fin 4) :
    ∀ t : Fin (betaActualJetOrder P p i), ∑ s : Fin p, (s.val : ZMod p)^t.val *
      ((if i = 3 then (-1 : ZMod p)^s.val else 1) *
        betaActualPoolCovector P p i (fun a => v (s,a))) = 0 := by
  intro t
  have h := ((betaActualJetKernel_iff P p v).mp hv).2 i t
  simpa only [betaActualJetWeight, mul_assoc, mul_left_comm] using h

end

end CatalanCore.Uniform.Content.Generic.UR
