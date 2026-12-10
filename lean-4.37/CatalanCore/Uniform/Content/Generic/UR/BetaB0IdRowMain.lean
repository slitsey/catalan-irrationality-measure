module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0IdRow

/-! # Beta B0 Id: the full row `R_0` and the pure covector rows -/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaId_arithRow (d a q cap : ℕ) (hcap : cap = q + min a d - min (a + q) d) :
    ((d - a : ℕ) : ℝ) + (cap : ℝ) = ((d : ℝ) - a) + max ((q : ℝ) - ((d : ℝ) - a)) 0 := by
  have key : ((d - a : ℕ) : ℤ) + (cap : ℤ) = ((d : ℤ) - a) + max ((q : ℤ) - ((d : ℤ) - a)) 0 := by
    omega
  have h2 := congrArg (Int.cast : ℤ → ℝ) key
  have h3 : max ((q : ℝ) - ((d : ℝ) - a)) 0 = (((max ((q : ℤ) - ((d : ℤ) - a)) 0 : ℤ)) : ℝ) := by
    push_cast; rfl
  rw [h3]
  push_cast at h2 ⊢
  linarith
theorem betaB0IdFull : BetaB0IdFull := by
  intro d π σ I e hF
  unfold betaIdxValR
  simp only [betaIdxAtom]
  rw [valR_rowAtom]
  simp only [betaSig, Nat.cast_zero, add_zero, zero_mul, sub_zero]
  have hm : ∑ k, I k * betaCR d π k = 7 / 2 - (e 0 + e 1 + e 2) := hF.mean
  have hk : ∀ k, ((d - (betaActiveAfter π k).card : ℕ) : ℝ) =
      betaCR d π k + max (0 - betaCR d π k) 0 := fun k => by
    simpa [betaCR] using
      betaId_arithRow d (betaActiveAfter π k).card 0 0 (by omega)
  have hsum := Finset.sum_congr rfl (fun k (_ : k ∈ univ) => congrArg (I k * ·) (hk k))
  simp only [mul_add, sum_add_distrib] at hsum
  have h3 := hF.e_minus
  unfold betaR0 betaK
  simp only [Nat.cast_zero]
  linarith

theorem betaB0IdPure : BetaB0IdPure := by
  intro d π σ I e hF hd p m
  have hσ := hF.plus
  have hA := betaId_f2_atom (betaSig d π σ) hσ hd p m
  unfold betaIdxValR
  simp only [betaIdxAtom]
  rw [hA, valR_rowAtom]
  simp only [betaSig]
  have hm : ∑ k, I k * betaCR d π k = 7 / 2 - (e 0 + e 1 + e 2) := hF.mean
  have hk : ∀ k, ((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
      (((p.val + (if m then 1 else 0)) + min (betaActiveAfter π k).card d -
          min ((betaActiveAfter π k).card + (p.val + (if m then 1 else 0))) d : ℕ) : ℝ) =
      betaCR d π k + max (((p.val + (if m then 1 else 0) : ℕ) : ℝ) - betaCR d π k) 0 :=
    fun k => by
      simpa [betaCR] using betaId_arithRow d (betaActiveAfter π k).card
        (p.val + (if m then 1 else 0)) _ rfl
  have hsum := Finset.sum_congr rfl (fun k (_ : k ∈ univ) => congrArg (I k * ·) (hk k))
  simp only [mul_add, sum_add_distrib] at hsum
  have h3 := hF.e_minus
  have hp := p.isLt
  unfold betaK betaEs
  simp only [mul_add, sum_add_distrib]
  rw [hsum]
  fin_cases p <;> cases m <;> simp [Finset.sum_range_succ, betaEσ] <;> linarith

end

end CatalanCore.Uniform.Content.Generic.UR
