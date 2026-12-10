module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFiniteModel
public import Mathlib.Tactic.Abel

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanMeasure.Parametric

def betaRowPrefixGain (cap : Fin 3 → ℕ) (i : Fin 3) : ℤ :=
  (cap i : ℤ) - (if i.val = 0 then 0 else cap (Fin.ofNat 3 (i.val-1)) : ℕ)

/-- The R-side finite affine form is the local width sum minus the
four jet budgets, plus the weighted prefix gains. -/
theorem betaRowAtom_finite_expand (P : Parameters) (p : ℕ) (D : BetaAtomSignature)
    (r : ℕ) (capA : Fin 5 → ℕ) (capL : Fin 3 → ℕ) (capM : ℕ) :
    (betaRowAtom D r capA capL capM).finiteValue P p =
      -(p : ℤ)*(r : ℤ) +
        (∑ i : Fin 5, (betaFiniteLength P p i : ℤ)*((D.dimension-(D.active i).card : ℕ)+(capA i : ℤ))) -
        (∑ j : Fin 4, ((p : ℤ)-(betaFiniteBounds P p j : ℤ))) +
        (∑ j : Fin 3, (((p : ℤ)-(betaFiniteBounds P p ((D.plusOrder[j.val]?.getD 0).castSucc) : ℤ))*
          betaRowPrefixGain capL j)) +
        (((p : ℤ)-(betaFiniteBounds P p 3 : ℤ))*(capM : ℤ)) := by
  let b := fun j : Fin 4 => (betaFiniteBounds P p j : ℤ)
  let μ := fun i : Fin 3 => (D.plusOrder[i.val]?.getD 0).castSucc
  let Δ := betaRowPrefixGain capL
  have hrow :
      (∑ j : Fin 4, (∑ i : Fin 3, if μ i = j then Δ i else 0)*b j) =
      ∑ i : Fin 3, Δ i*b (μ i) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    simp [ite_mul]
  have hminus : (∑ j : Fin 4, (if j = 3 then (capM : ℤ) else 0)*b j) =
      (capM : ℤ)*b 3 := by simp [ite_mul]
  have hsum : (∑ j : Fin 4, ((p : ℤ)-b j)) = 4*(p : ℤ)-∑ j : Fin 4, b j := by
    simp [sum_sub_distrib]
  have hw : (∑ j : Fin 3, ((p : ℤ)-b (μ j))*Δ j) =
      (p : ℤ)*(∑ j, Δ j) - ∑ j, Δ j*b (μ j) := by
    simp only [sub_mul,sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => mul_comm _ _
  unfold BetaEulerAtom.finiteValue betaRowAtom
  change (p : ℤ)*(-4-r+(∑ i : Fin 3, Δ i)+(capM : ℤ)) +
    (∑ i : Fin 5, (((D.dimension-(D.active i).card : ℕ) : ℤ)+(capA i : ℤ))*(betaFiniteLength P p i : ℤ)) +
    (∑ j : Fin 4, (1-(∑ i : Fin 3, if μ i = j then Δ i else 0)-
      (if j=3 then (capM : ℤ) else 0))*b j) =
      -(p : ℤ)*(r : ℤ) +
        (∑ i : Fin 5, (betaFiniteLength P p i : ℤ)*(((D.dimension-(D.active i).card : ℕ) : ℤ)+(capA i : ℤ))) -
        (∑ j : Fin 4, ((p : ℤ)-b j)) + (∑ j : Fin 3, ((p : ℤ)-b (μ j))*Δ j) +
        (((p : ℤ)-b 3)*(capM : ℤ))
  rw [hsum,hw]
  simp only [sub_mul,one_mul,sum_sub_distrib,hrow,hminus]
  have he (i : Fin 5) :
      (((D.dimension-(D.active i).card : ℕ) : ℤ)+(capA i : ℤ))*(betaFiniteLength P p i : ℤ) =
      (betaFiniteLength P p i : ℤ)*(((D.dimension-(D.active i).card : ℕ) : ℤ)+(capA i : ℤ)) :=
    mul_comm _ _
  simp only [he]
  ring

/-- Abel summation turns the successive savings into nonnegative
weights on the three prefix dimensions. -/
theorem betaRowPrefix_abel (m : Fin 3 → ℤ) (cap : Fin 3 → ℕ) :
    (∑ j : Fin 3, m j*betaRowPrefixGain cap j) =
      (m 0-m 1)*cap 0 + (m 1-m 2)*cap 1 + m 2*cap 2 := by
  simp [Fin.sum_univ_succ, betaRowPrefixGain,Fin.ofNat]
  ring

theorem betaRowPrefix_savings_mono (m : Fin 3 → ℤ) (cap cap' : Fin 3 → ℕ)
    (h01 : m 1 ≤ m 0) (h12 : m 2 ≤ m 1) (h2 : 0 ≤ m 2) (h : ∀ i, cap i ≤ cap' i) :
    (∑ j : Fin 3, m j*betaRowPrefixGain cap j) ≤
      ∑ j : Fin 3, m j*betaRowPrefixGain cap' j := by
  rw [betaRowPrefix_abel,betaRowPrefix_abel]
  have hm₀ := sub_nonneg.mpr h01
  have hm₁ := sub_nonneg.mpr h12
  gcongr <;> exact h _

end CatalanCore.Uniform.Content.Generic.UR
