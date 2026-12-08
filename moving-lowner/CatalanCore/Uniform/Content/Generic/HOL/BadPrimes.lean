module

public import CatalanCore.Uniform.Content.Generic.HOL.Hyper
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.Content

@[expose] public section

/-!
# Bad primes with causes (Lemma S4; ledger entry C07)

For a recurrence `R` over `ℚ` with dual operator `L_dual = Σ_j x^j Q_j(θ)`, `r` the top θ-degree:
the finite singular points are the roots of `s(x) = Σ_j [θ^r]Q_j · x^{j - jmin}` (Lemma S2).  A prime
`p` is bad for one of the causes of Lemma S4 (`s̃` the primitive integral form of `s`):
* `wild`: `p` divides the denominator of an exponent at `0` or `∞`;
* `toInf`: `p ∣ lc s̃` (a singular point goes to `∞`);   * `toZero`: `p ∣ s̃(0)`;
* `collision`: `p ∣ disc s̃` (two finite singular points collide);
* `evalPoint e`: `p ∣ num s̃(e)` or `p ∣ num e` or `p ∣ den e` for an evaluation point `e`.
Exponents at the finite singular points (Lemma S2's local Frobenius) are not part of this module.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

theorem HGData.natDegree_A (D : HGData K) : D.A.natDegree = Multiset.card D.alpha := by
  have : D.A = ((D.alpha.map fun a => -a).map fun a => Polynomial.X - Polynomial.C a).prod := by
    unfold HGData.A
    rw [Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp [sub_eq_add_neg]
  rw [this, natDegree_multiset_prod_X_sub_C_eq_card]; simp

theorem HGData.natDegree_Bc (D : HGData K) :
    (D.B.comp (Polynomial.X - Polynomial.C 1)).natDegree = Multiset.card D.beta := by
  have : (D.beta.map fun b => Polynomial.X - Polynomial.C (1 - b)) =
      (D.beta.map fun b => 1 - b).map fun a => Polynomial.X - Polynomial.C a := by
    rw [Multiset.map_map]; rfl
  rw [HGData.B_comp, this, natDegree_multiset_prod_X_sub_C_eq_card]; simp

theorem HGData.q0 (D : HGData K) :
    D.recur.q (0 : Fin (D.recur.d + 1)) = -(Polynomial.C D.Z * D.A) := by
  simp [Recurrence.q, HGData.recur]

theorem HGData.q1 (D : HGData K) :
    D.recur.q (1 : Fin (D.recur.d + 1)) = D.B.comp (Polynomial.X - Polynomial.C 1) := by
  simp [Recurrence.q, HGData.recur]

theorem HGData.dual_r (D : HGData K) (hZ : D.Z ≠ 0) :
    D.recur.dual.r = max (Multiset.card D.alpha) (Multiset.card D.beta) := by
  change Finset.univ.sup (fun i : Fin (D.recur.d + 1) => (D.recur.q i).natDegree) = _
  rw [show (Finset.univ : Finset (Fin (D.recur.d + 1))) = {0, 1} from rfl, Finset.sup_insert,
    Finset.sup_singleton, HGData.q0, HGData.q1, natDegree_neg, natDegree_C_mul hZ, D.natDegree_A,
    D.natDegree_Bc]

/-- The polynomial of finite singular points: `s(x) = Σ_j [θ^r] Q_j · x^{j - jmin}`. -/
def Recurrence.sPoly (R : Recurrence K) : K[X] :=
  ∑ j ∈ Finset.range (R.d + 1), Polynomial.C ((R.Q j).coeff R.dual.r) * Polynomial.X ^ (j - R.jmin)

/-- For a balanced order-1 term (`#α = #β`, `Z ≠ 0`): `s(x) = 1 - Z x`, singular point `1/Z`. -/
theorem HGData.sPoly_eq (D : HGData K) (hZ : D.Z ≠ 0)
    (hc : Multiset.card D.alpha = Multiset.card D.beta) :
    D.recur.sPoly = 1 - Polynomial.C D.Z * Polynomial.X := by
  have hr : D.recur.dual.r = Multiset.card D.beta := by rw [D.dual_r hZ, hc]; simp
  have hne : D.recur.Q 0 ≠ 0 := by
    rw [HGData.Q0, HGData.B_comp]
    apply Polynomial.Monic.ne_zero
    apply Polynomial.monic_multiset_prod_of_monic
    intro a _; exact Polynomial.monic_X_sub_C _
  have hjmin := D.recur.jmin_eq_zero hne
  have c0 : (D.recur.Q 0).coeff (Multiset.card D.beta) = 1 := by
    rw [HGData.Q0, ← D.natDegree_Bc]
    have hm : (D.B.comp (Polynomial.X - Polynomial.C 1)).Monic := by
      rw [HGData.B_comp]
      apply Polynomial.monic_multiset_prod_of_monic
      intro a _; exact Polynomial.monic_X_sub_C _
    exact hm.coeff_natDegree
  have c1 : (D.recur.Q 1).coeff (Multiset.card D.beta) = -D.Z := by
    rw [HGData.Q1, ← hc, ← D.natDegree_A]
    simp [D.A_monic.coeff_natDegree]
  unfold Recurrence.sPoly
  have hd : D.recur.d = 1 := rfl
  rw [hd, hr, hjmin]
  simp [Finset.sum_range_succ, c0, c1]
  ring

end

end CatalanCore.Uniform.Content.Generic.HOL
