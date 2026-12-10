module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaWildColumns
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaWildAffine
public import CatalanMeasure.GenD.TwoAdic

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Matrix Finset GaussField CatalanMeasure.Parametric CatalanMeasure.GenD.TwoAdic
  OAI.InternalCatalan
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def betaWildConstant : ℝ :=
  max (discrepancyNormFactor 0) (discrepancyNormFactor 1)

theorem betaWildConstant_pos : 0 < betaWildConstant :=
  zero_lt_one.trans_le ((one_le_discrepancyNormFactor 0).trans (le_max_left _ _))

def betaWildScalar (P : Parameters) (N j : ℕ) (t : Fin 3) (u : ℕ) : GaussK 2 Unit :=
  betaWildAffine (paramRawCoefficientScalar P 0 N j t u) (paramRawCoefficientScalar P 1 N j t u)

def betaWildSelectorOrder (P : Parameters) (N j : ℕ) (t : Fin 3) (u : ℕ) : ℤ :=
  if t = 0 then (P.C N : ℤ)
  else if t = 1 then 2 * (u : ℤ) + (j : ℤ) - (P.H N : ℤ)
  else (u : ℤ)

private theorem betaWildGaussEntry_norm (P : Parameters) {N r j : ℕ}
    (hj : j < P.L N) (t : Fin 3) (u : paramRawCoefficientIndex P N t) :
    gaussNormFn 2 Unit (algebraMap ℚ_[2] (GaussK 2 Unit)
      (paramRawCoefficientVector P N r j t u.val) * betaWildScalar P N j t u.val) ≤
    (8 * betaWildConstant * (P.H N : ℝ)^2) * (2 : ℝ)^(-betaWildSelectorOrder P N j t u.val) := by
  rw [betaWildScalar,← betaWildAffine_mul_left]
  apply betaWildAffine_norm_le
  · apply (betaRawCoefficientEntry_norm_le P 0 hj t u).trans
    unfold betaWildSelectorOrder
    gcongr
    exact le_max_left _ _
  · apply (betaRawCoefficientEntry_norm_le P 1 hj t u).trans
    unfold betaWildSelectorOrder
    gcongr
    exact le_max_right _ _

private theorem betaWildGaussDet_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) (GaussK 2 Unit))
    (U : Fin n → ℝ) (hU : ∀ i, 0 ≤ U i)
    (hM : ∀ i j, gaussNormFn 2 Unit (M i j) ≤ U j) :
    gaussNormFn 2 Unit M.det ≤ ∏ i, U i := by
  rw [Matrix.det_apply']
  apply betaGaussNorm_sum_le _ _ (Finset.prod_nonneg fun j _ => hU j)
  intro σ _
  rw [gaussNormFn_mul,betaGaussNorm_prod]
  have hsign : gaussNormFn 2 Unit ((Equiv.Perm.sign σ : ℤ) : GaussK 2 Unit) ≤ 1 := by
    rw [← map_intCast (algebraMap ℚ_[2] (GaussK 2 Unit)),gaussNormFn_algebraMap]
    exact Padic.norm_int_le_one _
  exact (mul_le_mul hsign
    (Finset.prod_le_prod₀ (fun i _ => gaussNormFn_nonneg 2 Unit _) (fun i _ => hM (σ i) i))
    (Finset.prod_nonneg (fun _ _ => gaussNormFn_nonneg 2 Unit _)) zero_le_one).trans_eq (one_mul _)

/-- The same three selectors as in GenD.TwoAdic bound the formal
Gauss term. The scalar interpolation occurs within each column. -/
theorem betaWildGaussTerm_norm (P : Parameters) {N : ℕ}
    (c : Fin (P.n N) → ↥(Ico (P.b N) (P.L N))) (hc : Function.Injective c)
    (τ : Fin (P.n N) → Fin 3)
    (u : ∀ k : Fin (P.n N), paramRawCoefficientIndex P N (τ k)) :
    gaussNormFn 2 Unit ((∏ k : Fin (P.n N), betaWildScalar P N (c k).val (τ k) (u k).val) *
      algebraMap ℚ_[2] (GaussK 2 Unit) (paramRawCoefficientMinor P N c τ u)) ≤
    (8 * betaWildConstant * (P.H N : ℝ)^2)^P.n N *
      (2 : ℝ)^(A2 (P.n N) (P.H N) (P.b N) + (3/2)*(P.n N : ℝ)) := by
  classical
  have hF := betaWildConstant_pos.le
  by_cases hz : paramRawCoefficientMinor P N c τ u = 0
  · rw [hz,map_zero,mul_zero]
    simpa [gaussNormFn_def] using (show 0 ≤
      (8 * betaWildConstant * (P.H N : ℝ)^2)^P.n N *
        (2 : ℝ)^(A2 (P.n N) (P.H N) (P.b N) + (3/2)*(P.n N : ℝ)) by positivity)
  let M := Matrix.of (fun r k : Fin (P.n N) =>
    algebraMap ℚ_[2] (GaussK 2 Unit) (paramRawCoefficientVector P N r.val (c k).val (τ k) (u k).val) *
      betaWildScalar P N (c k).val (τ k) (u k).val)
  have hm : M.det = (∏ k : Fin (P.n N), betaWildScalar P N (c k).val (τ k) (u k).val) *
      algebraMap ℚ_[2] (GaussK 2 Unit) (paramRawCoefficientMinor P N c τ u) := by
    rw [paramRawCoefficientMinor,RingHom.map_det]
    simp only [M,Matrix.det_apply',Matrix.of_apply,RingHom.mapMatrix_apply,Matrix.map_apply,
      Finset.prod_mul_distrib,mul_left_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  let v := fun k : Fin (P.n N) => betaWildSelectorOrder P N (c k).val (τ k) (u k).val
  let T := 8 * betaWildConstant * (P.H N : ℝ)^2
  have h := betaWildGaussDet_norm M (fun k => T * (2 : ℝ)^(-v k))
    (fun k => by dsimp [T]; positivity) (fun r k =>
      betaWildGaussEntry_norm P (r := r.val) (mem_Ico.mp (c k).property).2 (τ k) (u k))
  rw [hm,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  have hprod : (∏ k, (2 : ℝ)^(-v k)) = (2 : ℝ)^(-(∑ k, v k)) := by
    calc
      _ = ∏ k, (2 : ℝ)^(((-v k : ℤ) : ℝ)) := by simp only [Real.rpow_intCast]
      _ = (2 : ℝ)^(∑ k, (((-v k : ℤ) : ℝ))) :=
        (Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = (2 : ℝ)^(((-(∑ k, v k) : ℤ) : ℝ)) := by
        simp only [Int.cast_neg,Int.cast_sum,Finset.sum_neg_distrib]
      _ = _ := Real.rpow_intCast _ _
  rw [hprod] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by dsimp [T]; positivity))
  have hcol : Function.Injective (fun k => (c k).val) :=
    fun i j he => hc (Subtype.ext he)
  exact selector_zpow_le (P.n N) (P.H N) (P.C N) (P.b N) (n_le_C P N) τ
    (fun k => (u k).val) (fun k => (c k).val)
    (paramRawCoefficientMinor_exception_injOn P N c τ u hz)
    (paramRawCoefficientMinor_boundary_injOn P N c τ u hz) hcol
    (fun k => (mem_Ico.mp (c k).property).1)

end

end CatalanCore.Uniform.Content.Generic.UR
