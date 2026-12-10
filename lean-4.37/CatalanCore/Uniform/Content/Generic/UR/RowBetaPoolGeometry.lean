module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaToothWindows

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanMeasure.Parametric

/-- Every tooth lies in this same coordinate pool. The six varying
conditions impose the actual lower and upper windows. -/
def betaPoolG (P : Parameters) (p : ℕ) : Finset ℕ := Ico ((P.A 1+1)/p) (P.H 1/p+1)

def betaPoolF (P : Parameters) (p : ℕ) : Finset ℕ := Ico (P.L 1/p) (P.H 1/p+2)

def betaPoolJ (P : Parameters) (p : ℕ) : Finset ℕ := Ico (P.b 1/p+1) (P.L 1/p-P.q 1/p)

abbrev BetaPoolCoordinate (P : Parameters) (p : ℕ) := ↥(betaPoolG P p) ⊕ ↥(betaPoolF P p) ⊕ Unit

def betaPoolCompleteJets (P : Parameters) (p : ℕ) : ℕ :=
  P.h 1/p + (P.h 1+(p-1)/2)/p

theorem betaPoolJ_regular (P : Parameters) (p : ℕ) (hp : 0 < p) (hn : p ≤ P.n 1) :
    P.b 1/p+1 ≤ P.L 1/p-P.q 1/p := by
  have hB := Nat.mod_add_div (P.b 1) p
  have hQ := Nat.mod_add_div (P.q 1) p
  have hL : p*(P.b 1/p+1+P.q 1/p) ≤ P.L 1 := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    unfold Parameters.L
    omega
  have h := (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hL)
  omega

theorem betaPoolCard_subCommon (P : Parameters) {p : ℕ} (hp : 0 < p)
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) :
    (Fintype.card (BetaPoolCoordinate P p) : ℤ) - (betaPoolJ P p).card -
      betaPoolCompleteJets P p = betaFiniteChiZero P p + 3 := by
  have hA : P.A 1+1 ≤ P.H 1 := by unfold Parameters.H Parameters.C Parameters.L Parameters.A; omega
  have hLH : P.L 1 ≤ P.H 1 := by unfold Parameters.H Parameters.C; omega
  have hA' := Nat.div_le_div_right (c := p) hA
  have hL' := Nat.div_le_div_right (c := p) hLH
  have hJ := betaPoolJ_regular P p hp hn
  have hcard : Fintype.card (BetaPoolCoordinate P p) = (betaPoolG P p).card + ((betaPoolF P p).card+1) := by
    unfold BetaPoolCoordinate
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_unit,Fintype.card_coe,Fintype.card_coe]
  rw [hcard]
  simp only [betaPoolG,betaPoolF,betaPoolJ,Nat.card_Ico,betaPoolCompleteJets,betaFiniteChiZero]
  generalize (P.b 1/p) = b at *
  generalize (P.q 1/p) = q at *
  generalize (P.L 1/p) = l at *
  generalize (P.H 1/p) = h at *
  generalize ((P.A 1+1)/p) = a at *
  omega

/-- The common column range plus at most one column at each end
is the exact whole-tooth filter range. The lower column enters at
b mod p, the upper column leaves at L mod p. -/
theorem betaPoolJ_window (P : Parameters) {p s j : ℕ} (hs : s < p) (hn : p ≤ P.n 1) :
    ((betaToothEndpoint (P.b 1) p s ≤ (j : ℤ)) ∧
      (j : ℤ)+(P.q 1/p : ℕ) < betaToothEndpoint (P.L 1) p s) ↔
      j ∈ betaPoolJ P p ∨
      (P.b 1%p ≤ s ∧ j = P.b 1/p) ∨
      (s < P.L 1%p ∧ j = P.L 1/p-P.q 1/p) := by
  have hJ := betaPoolJ_regular P p (by omega) hn
  simp only [betaToothEndpoint,betaCeil_tooth _ _ _ hs,betaPoolJ,mem_Ico]
  generalize (P.b 1/p) = b at *
  generalize (P.q 1/p) = q at *
  generalize (P.L 1/p) = l at *
  split_ifs <;> omega

/-- The lower G digit is excluded before the A+1 cut and the upper
G digit is excluded from the H cut onward. -/
theorem betaPoolG_window (P : Parameters) {p s u : ℕ} (hs : s < p) :
    (P.A 1+1 ≤ u*p+s ∧ u*p+s < P.H 1) ↔
      u ∈ betaPoolG P p ∧
        (s < (P.A 1+1)%p → u ≠ (P.A 1+1)/p) ∧
        (P.H 1%p ≤ s → u ≠ P.H 1/p) := by
  have hp : 0 < p := by omega
  have ha := betaToothEndpoint_le_iff (P.A 1+1) p s u hp
  have hh := betaToothEndpoint_le_iff (P.H 1) p s u hp
  rw [← ha,← not_le,← hh]
  simp only [betaToothEndpoint,betaCeil_tooth _ _ _ hs,betaPoolG,mem_Ico]
  split_ifs <;> omega

/-- The F pool has one contact-controlled boundary slot and one
support-controlled boundary slot. -/
theorem betaPoolF_window (P : Parameters) {p s u : ℕ} (hs : s < p) :
    (P.L 1 ≤ u*p+s ∧ u*p+s < P.H 1+p) ↔
      u ∈ betaPoolF P p ∧
        (s < P.L 1%p → u ≠ P.L 1/p) ∧
        (P.H 1%p ≤ s → u ≠ P.H 1/p+1) := by
  have hp : 0 < p := by omega
  have ha := betaToothEndpoint_le_iff (P.L 1) p s u hp
  have hh := betaToothEndpoint_le_iff (P.H 1+p) p s u hp
  rw [← ha,← not_le,← hh]
  simp only [betaToothEndpoint,betaCeil_tooth _ _ _ hs,betaPoolF,mem_Ico,
    Nat.add_mod_right, Nat.add_div_right _ hp]
  split_ifs <;> omega

end CatalanCore.Uniform.Content.Generic.UR
