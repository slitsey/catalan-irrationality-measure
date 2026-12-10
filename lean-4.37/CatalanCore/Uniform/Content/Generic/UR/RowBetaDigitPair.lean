module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDigits

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Finset OAI.InternalCatalan CatalanMeasure.Parametric

noncomputable section

def betaRowF (P : Parameters) (N p r : ℕ) : (ZMod p)[X] :=
  X * (CatalanMeasure.Parametric.rowP P N r).map (Int.castRingHom (ZMod p)) * oddPrimeWeight p

def betaRowG (P : Parameters) (N p r : ℕ) : (ZMod p)[X] :=
  (CatalanMeasure.Parametric.rowD P N r).map (Int.castRingHom (ZMod p))

theorem betaRowPolynomial_support (P : Parameters) {N r i : ℕ}
    (hr : r < P.n N) (hi : P.H N ≤ i) :
    (CatalanMeasure.Parametric.rowP P N r).coeff i = 0 ∧ (CatalanMeasure.Parametric.rowD P N r).coeff i = 0 := by
  have hC : 0 < P.C N := by unfold Parameters.C Parameters.L; omega
  have hdeg (f : ℤ[X]) :
      (((1-X : ℤ[X])^P.h N) * reversedRow (P.C N) f).natDegree ≤ P.H N-1 := by
    calc
      _ ≤ ((1-X : ℤ[X])^P.h N).natDegree + (reversedRow (P.C N) f).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ P.h N + (P.C N-1) := Nat.add_le_add (rowFactor_natDegree_le P N)
        (reversedRow_natDegree_le _ _)
      _ ≤ P.H N - 1 := by unfold Parameters.H; omega
  have hH : 0 < P.H N := by unfold Parameters.H; omega
  have hPi : (CatalanMeasure.Parametric.rowP P N r).natDegree < i := by
    exact lt_of_le_of_lt (hdeg _) (by omega)
  have hDi : (CatalanMeasure.Parametric.rowD P N r).natDegree < i := by
    unfold CatalanMeasure.Parametric.rowD
    rw [mul_assoc]
    exact lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans (hdeg _)) (by omega)
  exact ⟨coeff_eq_zero_of_natDegree_lt hPi, coeff_eq_zero_of_natDegree_lt hDi⟩

/-- The two blocks of the actual first digit use the specified row
polynomials on the column tooth. The zeroth F digit uses the signed
moment at index -1, including its finite boundary convention. -/
theorem betaToothDigit_pair (P : Parameters) {p r j : ℕ} [hp : Fact p.Prime]
    (hr : r < P.n 1) :
    betaToothDigit P p r j =
      (∑ u ∈ range (P.H 1+1), (betaRowF P 1 p r).coeff (u*p+j%p) *
        palindromicRatResidue p (momentRatSigned ((u : ℤ)-1) (j/p))) -
      (3/2 : ZMod p) * ∑ u ∈ range (P.H 1), (betaRowG P 1 p r).coeff (u*p+j%p) *
        palindromicRatResidue p (zetaRat u (j/p)) := by
  let f := (CatalanMeasure.Parametric.rowP P 1 r).map (Int.castRingHom (ZMod p))
  let g := betaRowG P 1 p r
  have hF (i : ℕ) (hi : P.H 1 ≤ i) : f.coeff i = 0 := by
    simp [f, (betaRowPolynomial_support P hr hi).1]
  have hG (i : ℕ) (hi : P.H 1 ≤ i) : g.coeff i = 0 := by
    simp [g, betaRowG, (betaRowPolynomial_support P hr hi).2]
  have hell := Nat.mod_lt j hp.out.pos
  have hdecomp : j = j/p*p+j%p := by
    simpa only [Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div j p).symm
  have hP := oddPrime_P_coefficient_contraction_support (k:=j/p) hp.out.pos hell f hF
    (fun v => palindromicRatResidue p (momentRatSigned v (j/p)))
  have hD := oddPrime_residue_sum_gather hp.out.pos hell (fun i => g.coeff i)
    (fun v => palindromicRatResidue p (zetaRat v (j/p))) hG
  simp only [f, g, betaRowG, coeff_map, ZModIntCast_apply, ← hdecomp] at hP hD
  unfold betaToothDigit betaRowF betaRowG
  simp only [coeff_map,ZModIntCast_apply]
  rw [← hP, ← hD]
  apply congrArg₂ (fun a b : ZMod p => a-(3/2)*b) rfl
  apply sum_congr rfl
  intro i _
  simp only [mul_ite,mul_zero]

end

end CatalanCore.Uniform.Content.Generic.UR
