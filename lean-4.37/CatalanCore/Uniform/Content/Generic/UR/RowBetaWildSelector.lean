module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaWildColumns
public import CatalanMeasure.GenD.TwoAdic

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial CatalanMeasure.Parametric OAI.InternalCatalan Finset
open CatalanMeasure.GenD.TwoAdic
open scoped BigOperators Topology

noncomputable section

private theorem betaProd_two_zpow_neg {ι : Type*} [Fintype ι] (v : ι → ℤ) :
    (∏ k, (2 : ℝ) ^ (-v k)) = (2 : ℝ) ^ (-(∑ k, v k)) := by
  classical
  calc
    _ = ∏ k, (2 : ℝ) ^ (((-v k) : ℤ) : ℝ) := by
      simp only [Real.rpow_intCast]
    _ = (2 : ℝ) ^ (∑ k, (((-v k) : ℤ) : ℝ)) :=
      (Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2) _ _).symm
    _ = (2 : ℝ) ^ (((-(∑ k, v k)) : ℤ) : ℝ) := by
      simp only [Int.cast_neg, Int.cast_sum, Finset.sum_neg_distrib]
    _ = _ := Real.rpow_intCast _ _

theorem betaRawCoefficientTerm_norm_le_zpow (P : Parameters) (z : ℚ)
    {N : ℕ}
    (c : Fin (P.n N) → ↥(Finset.Ico (P.b N) (P.L N)))
    (τ : Fin (P.n N) → Fin 3)
    (u : ∀ k : Fin (P.n N), paramRawCoefficientIndex P N (τ k)) :
    ‖(∏ k : Fin (P.n N), paramRawCoefficientScalar P z N (c k).val (τ k) (u k).val) *
        paramRawCoefficientMinor P N c τ u‖ ≤
      (8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2) ^ P.n N *
        (2 : ℝ) ^ (-(∑ k : Fin (P.n N),
          if τ k = 0 then (P.C N : ℤ)
          else if τ k = 1 then 2 * ((u k).val : ℤ) + ((c k).val : ℤ) - (P.H N : ℤ)
          else ((u k).val : ℤ))) := by
  classical
  have hF := discrepancyNormFactor_nonneg z
  rw [rawCoefficientTerm_eq_det]
  calc
    _ ≤ ∏ k : Fin (P.n N),
        (8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2) *
          (2 : ℝ) ^ (-(if τ k = 0 then (P.C N : ℤ)
            else if τ k = 1 then 2 * ((u k).val : ℤ) + ((c k).val : ℤ) - (P.H N : ℤ)
            else ((u k).val : ℤ))) := by
      apply padic_two_det_norm_le_prod_column
      · intro k
        positivity
      · intro r k
        exact betaRawCoefficientEntry_norm_le P z
          (Finset.mem_Ico.mp (c k).property).2 (τ k) (u k)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, betaProd_two_zpow_neg]

set_option backward.isDefEq.respectTransparency false in
theorem betaRawCoefficientTerm_norm_le (P : Parameters) (z : ℚ)
    {N : ℕ}
    (c : Fin (P.n N) → ↥(Finset.Ico (P.b N) (P.L N))) (hc : Function.Injective c)
    (τ : Fin (P.n N) → Fin 3)
    (u : ∀ k : Fin (P.n N), paramRawCoefficientIndex P N (τ k)) :
    ‖(∏ k : Fin (P.n N), paramRawCoefficientScalar P z N (c k).val (τ k) (u k).val) *
        paramRawCoefficientMinor P N c τ u‖ ≤
      (8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2) ^ P.n N *
        (2 : ℝ) ^ (A2 (P.n N) (P.H N) (P.b N) + (3 / 2) * (P.n N : ℝ)) := by
  have hF := discrepancyNormFactor_nonneg z
  by_cases hz : paramRawCoefficientMinor P N c τ u = 0
  · rw [hz, mul_zero, norm_zero]
    positivity
  have hj : Function.Injective (fun k => (c k).val) := by
    intro i j hij
    exact hc (Subtype.ext hij)
  have hp := selector_zpow_le (P.n N) (P.H N) (P.C N) (P.b N) (n_le_C P N) τ
    (fun k => (u k).val) (fun k => (c k).val)
    (paramRawCoefficientMinor_exception_injOn P N c τ u hz)
    (paramRawCoefficientMinor_boundary_injOn P N c τ u hz) hj
    (fun k => (Finset.mem_Ico.mp (c k).property).1)
  exact (betaRawCoefficientTerm_norm_le_zpow P z c τ u).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))

theorem betaRawColumnMinor_norm_le (P : Parameters) (z : ℚ)
    {N : ℕ}
    (c : Fin (P.n N) → ↥(Finset.Ico (P.b N) (P.L N))) (hc : Function.Injective c)
    (τ : Fin (P.n N) → Fin 3) :
    ‖Matrix.det (Matrix.of fun r k : Fin (P.n N) =>
      paramRawColumnTerm P z N r.val (c k).val (τ k))‖ ≤
      (8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2) ^ P.n N *
        (2 : ℝ) ^ (A2 (P.n N) (P.H N) (P.b N) + (3 / 2) * (P.n N : ℝ)) := by
  classical
  have hF := discrepancyNormFactor_nonneg z
  rw [paramRawColumnMinor_coefficient_expansion]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro u hu
  exact betaRawCoefficientTerm_norm_le P z c hc τ u

theorem betaRawMinor_twoAdic_norm_le (P : Parameters) (z : ℚ)
    {N : ℕ} (hg : 2 * P.g N < P.n N)
    (c : Fin (P.n N) → ↥(Finset.Ico (P.b N) (P.L N))) (hc : Function.Injective c) :
    ‖(paramRawMinorRat P z N c : ℚ_[2])‖ ≤
      (8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2) ^ P.n N *
        (2 : ℝ) ^ (A2 (P.n N) (P.H N) (P.b N) + (3 / 2) * (P.n N : ℝ)) := by
  classical
  have hF := discrepancyNormFactor_nonneg z
  rw [betaRawMinor_twoAdic_columnExpansion P z hg c]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro τ hτ
  exact betaRawColumnMinor_norm_le P z c hc τ

/-- The 2-adic norm of the determinant under the Chebyshev degree guard. -/
theorem betaDeterminant_twoAdic_norm_le (P : Parameters) (z : ℚ)
    {N : ℕ} (hg : 2 * P.g N < P.n N) :
    ‖(CatalanMeasure.Parametric.determinantRat P z N : ℚ_[2])‖ ≤
      (8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2) ^ P.n N *
        (2 : ℝ) ^ (A2 (P.n N) (P.H N) (P.b N) + (3 / 2) * (P.n N : ℝ)) := by
  classical
  have hF := discrepancyNormFactor_nonneg z
  rw [paramDeterminantRat_eq_sum_raw_minors]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro c hc
  rw [norm_mul]
  calc
    _ ≤ 1 * ((8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2) ^ P.n N *
        (2 : ℝ) ^ (A2 (P.n N) (P.H N) (P.b N) + (3 / 2) * (P.n N : ℝ))) :=
      mul_le_mul (Padic.norm_int_le_one _)
        (betaRawMinor_twoAdic_norm_le P z hg c (Finset.mem_filter.mp hc).2)
        (norm_nonneg _) (by norm_num)
    _ = _ := one_mul _

/-- The 2-adic valuation lower bound.  The positivity of `A2 + 3n/2` is not needed. -/
theorem betaDeterminant_twoAdic_valuation_lower (P : Parameters) (z : ℚ)
    {N : ℕ} (hg : 2 * P.g N < P.n N) (hHpos : 0 < P.H N) (hd : CatalanMeasure.Parametric.determinantRat P z N ≠ 0) :
    -(A2 (P.n N) (P.H N) (P.b N) + (3 / 2) * (P.n N : ℝ)) -
        (P.n N : ℝ) * Real.logb 2 (8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2) ≤
      (padicValRat 2 (CatalanMeasure.Parametric.determinantRat P z N) : ℝ) := by
  have hd₂ : (CatalanMeasure.Parametric.determinantRat P z N : ℚ_[2]) ≠ 0 := by exact_mod_cast hd
  have hF : 0 < discrepancyNormFactor z :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (one_le_discrepancyNormFactor z)
  have hH : 0 < (P.H N : ℝ) := by exact_mod_cast hHpos
  have hA : 0 < 8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2 := by positivity
  have hApow : (8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2) ^ P.n N ≠ 0 :=
    ne_of_gt (pow_pos hA _)
  have hE : (2 : ℝ) ^ (A2 (P.n N) (P.H N) (P.b N) + (3 / 2) * (P.n N : ℝ)) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (norm_pos_iff.mpr hd₂) (betaDeterminant_twoAdic_norm_le P z hg)
  rw [Padic.norm_eq_zpow_neg_valuation hd₂, Padic.valuation_ratCast] at hl
  simp only [Nat.cast_ofNat] at hl
  rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1),
    Real.logb_mul hApow hE, Real.logb_pow,
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hl
  simp only [Int.cast_neg] at hl
  nlinarith only [hl]

end

end CatalanCore.Uniform.Content.Generic.UR
