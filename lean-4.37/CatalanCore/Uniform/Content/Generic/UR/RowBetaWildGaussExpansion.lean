module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaWildGaussTerms

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL
open Polynomial Matrix Finset GaussField CatalanMeasure.Parametric CatalanMeasure.GenD.TwoAdic
  OAI.InternalCatalan
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem betaWildDet_expand_columns {n : ℕ} {I : Fin n → Type*} [∀ j, Fintype (I j)]
    (a : (i j : Fin n) → I j → GaussK 2 Unit) :
    (Matrix.of fun i j : Fin n => ∑ u, a i j u).det =
      ∑ f : ∀ j, I j, (Matrix.of fun i j : Fin n => a i j (f j)).det := by
  classical
  simp only [Matrix.det_apply',Matrix.of_apply,Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

private def betaWildRawEntry (P : Parameters) (N r j : ℕ) : GaussK 2 Unit :=
  betaWildAffine (rawEntryRat P 0 N r j : ℚ_[2]) (rawEntryRat P 1 N r j : ℚ_[2])

private def betaWildColumn (P : Parameters) (N r j : ℕ) (t : Fin 3) : GaussK 2 Unit :=
  betaWildAffine (paramRawColumnTerm P 0 N r j t) (paramRawColumnTerm P 1 N r j t)

private theorem betaWildRawEntry_expand (P : Parameters) {N r j : ℕ}
    (hg : 2*P.g N < P.n N) (hr : r < P.n N) (hj : j < P.L N) :
    betaWildRawEntry P N r j = ∑ t : Fin 3, betaWildColumn P N r j t := by
  have eq (z : ℚ) : (rawEntryRat P z N r j : ℚ_[2]) =
      ∑ t : Fin 3, paramRawColumnTerm P z N r j t := by
    rw [paramRawColumnTerm_sum]
    exact betaRawEntry_twoAdic_decomposition P z hg hr hj
  rw [betaWildRawEntry,eq 0,eq 1,betaWildAffine_sum]
  rfl

private theorem betaWildColumn_expand (P : Parameters) (N r j : ℕ) (t : Fin 3) :
    betaWildColumn P N r j t =
      ∑ u : paramRawCoefficientIndex P N t,
        algebraMap ℚ_[2] (GaussK 2 Unit) (paramRawCoefficientVector P N r j t u.val) *
          betaWildScalar P N j t u.val := by
  unfold betaWildColumn
  rw [paramRawColumnTerm_coefficient_expansion,paramRawColumnTerm_coefficient_expansion,betaWildAffine_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [betaWildScalar,betaWildAffine_mul_left]

private theorem betaWildDet_product_column {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaussK 2 Unit)) (c : Fin n → GaussK 2 Unit) :
    (Matrix.of fun i j : Fin n => A i j*c j).det = (∏ j, c j)*A.det := by
  rw [Matrix.det_apply',Matrix.det_apply',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply]
  rw [Finset.prod_mul_distrib]
  ring

private theorem betaWildColumnMinor_expand (P : Parameters) (N : ℕ)
    (c : Fin (P.n N) → ↥(Ico (P.b N) (P.L N))) (τ : Fin (P.n N) → Fin 3) :
    (Matrix.of fun i j : Fin (P.n N) => betaWildColumn P N i.val (c j).val (τ j)).det =
      ∑ u : ∀ k, paramRawCoefficientIndex P N (τ k),
        (∏ k : Fin (P.n N), betaWildScalar P N (c k).val (τ k) (u k).val) *
          algebraMap ℚ_[2] (GaussK 2 Unit) (paramRawCoefficientMinor P N c τ u) := by
  classical
  simp only [betaWildColumn_expand]
  rw [betaWildDet_expand_columns]
  apply Finset.sum_congr rfl
  intro u _
  rw [paramRawCoefficientMinor,RingHom.map_det]
  exact betaWildDet_product_column _ _

private def betaWildRawMinor (P : Parameters) (N : ℕ)
    (c : Fin (P.n N) → ↥(Ico (P.b N) (P.L N))) : GaussK 2 Unit :=
  (Matrix.of fun i j : Fin (P.n N) => betaWildRawEntry P N i.val (c j).val).det

theorem betaWildBoundFactor_nonneg (P : Parameters) (N : ℕ) :
    0 ≤ (8 * betaWildConstant * (P.H N : ℝ)^2)^P.n N *
      (2 : ℝ)^(A2 (P.n N) (P.H N) (P.b N) + (3/2)*(P.n N : ℝ)) := by
  have := betaWildConstant_pos
  positivity

private theorem betaWildRawMinor_norm (P : Parameters) (N : ℕ) (hg : 2*P.g N < P.n N)
    (c : Fin (P.n N) → ↥(Ico (P.b N) (P.L N))) (hc : Function.Injective c) :
    gaussNormFn 2 Unit (betaWildRawMinor P N c) ≤
      (8 * betaWildConstant * (P.H N : ℝ)^2)^P.n N *
        (2 : ℝ)^(A2 (P.n N) (P.H N) (P.b N) + (3/2)*(P.n N : ℝ)) := by
  classical
  unfold betaWildRawMinor
  have hm : (Matrix.of fun i j : Fin (P.n N) => betaWildRawEntry P N i.val (c j).val) =
      (Matrix.of fun i j : Fin (P.n N) => ∑ t : Fin 3, betaWildColumn P N i.val (c j).val t) := by
    ext i j
    exact betaWildRawEntry_expand P hg i.isLt (mem_Ico.mp (c j).property).2
  rw [hm,betaWildDet_expand_columns]
  apply betaGaussNorm_sum_le _ _ (betaWildBoundFactor_nonneg P N)
  intro τ _
  rw [betaWildColumnMinor_expand]
  apply betaGaussNorm_sum_le _ _ (betaWildBoundFactor_nonneg P N)
  intro u _
  exact betaWildGaussTerm_norm P c hc τ u

private theorem betaWildFiltered_apply (S : BetaScheme) (N : ℕ)
    (i j : Fin ((betaParametersAt S N).n 1)) :
    betaRawGaussMatrix 2 S N i j =
      betaWildAffine (betaRawMatrix S N 0 i j : ℚ_[2]) (betaRawMatrix S N 1 i j : ℚ_[2]) := by
  let P := betaParametersAt S N
  simp only [betaRawGaussMatrix,betaRawMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.map_apply,measureCatalanMatrix,measureBaseMatrix,Matrix.of_apply]
  rw [filteredEntryRat_affine P 1]
  simp [betaWildAffine,betaGaussRat,P]
  ring

private theorem betaWildFiltered_mul (S : BetaScheme) (N : ℕ)
    (i j : Fin ((betaParametersAt S N).n 1)) :
    let P := betaParametersAt S N
    betaRawGaussMatrix 2 S N i j =
      ∑ a : ↥(Ico (P.b 1) (P.L 1)),
        (paramRawFilterInt P 1 a j : GaussK 2 Unit) * betaWildRawEntry P 1 i.val a.val := by
  let P := betaParametersAt S N
  have eq (z : ℚ) : (betaRawMatrix S N z i j : ℚ_[2]) =
      ∑ a : ↥(Ico (P.b 1) (P.L 1)),
        (paramRawFilterInt P 1 a j : ℚ_[2])*(rawEntryRat P z 1 i.val a.val : ℚ_[2]) := by
    have h := congrArg (fun M : Matrix (Fin (P.n 1)) (Fin (P.n 1)) ℚ => M i j)
      (paramFilteredMatrixRat_eq_raw_mul_filter P z 1)
    simpa only [betaRawMatrix,Matrix.of_apply,Matrix.mul_apply,paramRawMatrixRat,
      Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,mul_comm] using congrArg (fun z : ℚ => (z : ℚ_[2])) h
  rw [betaWildFiltered_apply,eq 0,eq 1,betaWildAffine_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [betaWildAffine_mul_left,map_intCast]
  rfl

private theorem betaWildFiltered_expand (S : BetaScheme) (N : ℕ) :
    let P := betaParametersAt S N
    (betaRawGaussMatrix 2 S N).det =
      ∑ c : Fin (P.n 1) → ↥(Ico (P.b 1) (P.L 1)) with Function.Injective c,
        (∏ j : Fin (P.n 1), (paramRawFilterInt P 1 (c j) j : GaussK 2 Unit)) *
          betaWildRawMinor P 1 c := by
  classical
  let P := betaParametersAt S N
  have hmat : betaRawGaussMatrix 2 S N = Matrix.of (fun i j : Fin (P.n 1) =>
      ∑ a : ↥(Ico (P.b 1) (P.L 1)), betaWildRawEntry P 1 i.val a.val *
        (paramRawFilterInt P 1 a j : GaussK 2 Unit)) := by
    ext i j
    simpa only [Matrix.of_apply,mul_comm] using betaWildFiltered_mul S N i j
  rw [hmat,betaWildDet_expand_columns]
  change (∑ c : Fin (P.n 1) → ↥(Ico (P.b 1) (P.L 1)), _) = _
  rw [Finset.sum_filter]
  symm
  apply Finset.sum_congr rfl
  intro c _
  have ht : (Matrix.of fun i j : Fin (P.n 1) =>
      betaWildRawEntry P 1 i.val (c j).val * (paramRawFilterInt P 1 (c j) j : GaussK 2 Unit)).det =
      (∏ j : Fin (P.n 1), (paramRawFilterInt P 1 (c j) j : GaussK 2 Unit)) * betaWildRawMinor P 1 c :=
    betaWildDet_product_column (Matrix.of (fun i j : Fin (P.n 1) => betaWildRawEntry P 1 i.val (c j).val))
      (fun j => (paramRawFilterInt P 1 (c j) j : GaussK 2 Unit))
  rw [ht]
  by_cases hc : Function.Injective c
  · rw [if_pos hc]
  · rw [if_neg hc]
    simp only [Function.Injective,not_forall] at hc
    obtain ⟨i,j,hij,hne⟩ := hc
    have hm : betaWildRawMinor P 1 c = 0 := by
      unfold betaWildRawMinor
      apply Matrix.det_zero_of_column_eq hne
      intro r
      simp only [Matrix.of_apply,hij]
    rw [hm,mul_zero]

/-- The GenD.TwoAdic selector estimate for the actual free pencil. -/
theorem betaWildGaussMatrix_norm (S : BetaScheme) (N : ℕ)
    (hg : 2*(betaParametersAt S N).g 1 < (betaParametersAt S N).n 1) :
    let P := betaParametersAt S N
    gaussNormFn 2 Unit (betaRawGaussMatrix 2 S N).det ≤
      (8 * betaWildConstant * (P.H 1 : ℝ)^2)^P.n 1 *
        (2 : ℝ)^(A2 (P.n 1) (P.H 1) (P.b 1) + (3/2)*(P.n 1 : ℝ)) := by
  let P := betaParametersAt S N
  rw [betaWildFiltered_expand]
  apply betaGaussNorm_sum_le _ _ (betaWildBoundFactor_nonneg P 1)
  intro c hc
  rw [gaussNormFn_mul,betaGaussNorm_prod]
  have hprod : (∏ j : Fin (P.n 1), gaussNormFn 2 Unit
      (paramRawFilterInt P 1 (c j) j : GaussK 2 Unit)) ≤ 1 := by
    refine (Finset.prod_le_prod₀ (fun _ _ => gaussNormFn_nonneg 2 Unit _)
      (g := fun _ => (1 : ℝ)) (fun j _ => ?_)).trans_eq (by simp)
    rw [← map_intCast (algebraMap ℚ_[2] (GaussK 2 Unit)),gaussNormFn_algebraMap]
    exact Padic.norm_int_le_one _
  exact (mul_le_mul hprod (betaWildRawMinor_norm P 1 hg c (Finset.mem_filter.mp hc).2)
    (gaussNormFn_nonneg 2 Unit _) zero_le_one).trans_eq (one_mul _)

end

end CatalanCore.Uniform.Content.Generic.UR
