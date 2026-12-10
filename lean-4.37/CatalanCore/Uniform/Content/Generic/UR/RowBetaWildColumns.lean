module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaParametricContact
public import CatalanMeasure.Parametric.TwoAdicCoefficientEntryBounds

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial CatalanMeasure.Parametric OAI.InternalCatalan Finset
open scoped BigOperators Topology

noncomputable section

theorem betaRawEntry_twoAdic_decomposition (P : Parameters) (q : ℚ) {N r j : ℕ}
    (hg : 2 * P.g N < P.n N) (hr : r < P.n N) (hj : j < P.L N) :
    (CatalanMeasure.Parametric.rawEntryRat P q N r j : ℚ_[2]) =
      paramSmoothingColumn P N r j + paramExceptionColumn P q N r j + paramBoundaryColumn P N r j := by
  classical
  have hjH : j < P.H N := by
    have hLH : P.L N ≤ P.H N := by unfold Parameters.H Parameters.C;omega
    exact lt_of_lt_of_le hj hLH
  have hcontact :
      (∑ i ∈ Finset.range (P.H N),
        ((CatalanMeasure.Parametric.rowP P N r).coeff i : ℚ_[2]) *
          (centralCoeffKernel ((j : ℤ) - i - 1) : ℚ_[2])) =
        ((CatalanMeasure.Parametric.rowD P N r).coeff j : ℚ_[2]) := by
    exact_mod_cast betaParametricContact hg hr hj
  have hdelta :
      (∑ i ∈ Finset.range (P.H N),
        ((CatalanMeasure.Parametric.rowD P N r).coeff i : ℚ_[2]) * (if i = j then 1 else 0)) =
        ((CatalanMeasure.Parametric.rowD P N r).coeff j : ℚ_[2]) := by
    simp [Finset.mem_range, hjH]
  have hE :
      (∑ i ∈ Finset.range (P.H N),
        ((CatalanMeasure.Parametric.rowP P N r).coeff i : ℚ_[2]) *
          ((4 * (q : ℚ_[2]) - smoothingMoment 0 0) *
            (centralCoeffKernel ((i : ℤ) - (j : ℤ)) : ℚ_[2]))) =
        paramExceptionColumn P q N r j := by
    unfold paramExceptionColumn
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hB :
      (∑ i ∈ Finset.range (P.H N),
        ((CatalanMeasure.Parametric.rowP P N r).coeff i : ℚ_[2]) *
          ((-smoothingMoment 0 1) *
            (centralCoeffKernel ((j : ℤ) - (i : ℤ) - 1) : ℚ_[2]))) =
        (-smoothingMoment 0 1) * ((CatalanMeasure.Parametric.rowD P N r).coeff j : ℚ_[2]) := by
    rw [← hcontact, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hentrysum :
      (∑ i ∈ Finset.range (P.H N),
        ((CatalanMeasure.Parametric.rowP P N r).coeff i : ℚ_[2]) *
          ((momentRat i j : ℚ_[2]) + (4 * (q : ℚ_[2])) *
            (centralCoeffKernel ((i : ℤ) - (j : ℤ)) : ℚ_[2]))) =
        paramSmoothingColumn P N r j + paramExceptionColumn P q N r j +
          (-smoothingMoment 0 1) * ((CatalanMeasure.Parametric.rowD P N r).coeff j : ℚ_[2]) := by
    simp_rw [smoothingMoment_discrepancies q, mul_add, Finset.sum_add_distrib]
    rw [hE, hB]
    rfl
  have hboundary : paramBoundaryColumn P N r j =
      (-smoothingMoment 0 1) * ((CatalanMeasure.Parametric.rowD P N r).coeff j : ℚ_[2]) -
        (3 / 2 : ℚ_[2]) *
          ∑ i ∈ Finset.range (P.H N),
            ((CatalanMeasure.Parametric.rowD P N r).coeff i : ℚ_[2]) * (zetaRat i j : ℚ_[2]) := by
    unfold paramBoundaryColumn
    calc
      _ = (-smoothingMoment 0 1) *
          (∑ i ∈ Finset.range (P.H N),
            ((CatalanMeasure.Parametric.rowD P N r).coeff i : ℚ_[2]) * (if i = j then 1 else 0)) -
          (3 / 2 : ℚ_[2]) *
            ∑ i ∈ Finset.range (P.H N),
              ((CatalanMeasure.Parametric.rowD P N r).coeff i : ℚ_[2]) * (zetaRat i j : ℚ_[2]) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [hdelta]
  have hrawcast : (CatalanMeasure.Parametric.rawEntryRat P q N r j : ℚ_[2]) =
      (∑ i ∈ Finset.range (P.H N),
        ((CatalanMeasure.Parametric.rowP P N r).coeff i : ℚ_[2]) *
          ((momentRat i j : ℚ_[2]) + (4 * (q : ℚ_[2])) *
            (centralCoeffKernel ((i : ℤ) - (j : ℤ)) : ℚ_[2]))) -
        (3 / 2 : ℚ_[2]) *
          ∑ i ∈ Finset.range (P.H N),
            ((CatalanMeasure.Parametric.rowD P N r).coeff i : ℚ_[2]) * (zetaRat i j : ℚ_[2]) := by
    simp only [CatalanMeasure.Parametric.rawEntryRat, Rat.cast_sub, Rat.cast_mul, Rat.cast_sum,
      Rat.cast_add, Rat.cast_ofNat, Rat.cast_div, Rat.cast_intCast]
  rw [hrawcast, hentrysum, hboundary]
  ring

theorem betaRawMinor_twoAdic_columnExpansion (P : Parameters)  (z : ℚ) {N : ℕ} (hg : 2 * P.g N < P.n N)
    (c : Fin (P.n N) → ↥(Finset.Ico (P.b N) (P.L N))) :
    (paramRawMinorRat P z N c : ℚ_[2]) =
      ∑ τ : Fin (P.n N) → Fin 3,
        Matrix.det (Matrix.of fun r k : Fin (P.n N) =>
          paramRawColumnTerm P z N r.val (c k).val (τ k)) := by
  classical
  have hmatrix :
      (Matrix.of fun r k : Fin (P.n N) => (CatalanMeasure.Parametric.rawEntryRat P z N r.val (c k).val : ℚ_[2])) =
        (Matrix.of fun r k : Fin (P.n N) =>
          ∑ t : Fin 3, paramRawColumnTerm P z N r.val (c k).val t) := by
    ext r k
    simp only [Matrix.of_apply, paramRawColumnTerm_sum]
    exact betaRawEntry_twoAdic_decomposition P z hg r.isLt
      (Finset.mem_Ico.mp (c k).property).2
  rw [paramRawMinorRat_cast_two_adic, hmatrix]
  simp only [Matrix.det_apply', Matrix.of_apply, Finset.prod_univ_sum,
    Finset.mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]

theorem betaRawCoefficientEntry_norm_le (P : Parameters) (z : ℚ) {N r j : ℕ}
    (hj : j < P.L N) (t : Fin 3) (u : paramRawCoefficientIndex P N t) :
    ‖paramRawCoefficientVector P N r j t u.val * paramRawCoefficientScalar P z N j t u.val‖ ≤
      (8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2) *
        (2 : ℝ) ^ (-(if t = 0 then (P.C N : ℤ)
          else if t = 1 then 2 * (u.val : ℤ) + (j : ℤ) - (P.H N : ℤ)
          else (u.val : ℤ))) := by
  have hjH : j < P.H N := by unfold Parameters.H Parameters.C at *;omega
  have hHone : 1 ≤ (P.H N : ℝ) := by
    have hH : 1 ≤ P.H N := by omega
    exact_mod_cast hH
  have hHsq : 1 ≤ (P.H N : ℝ) ^ 2 := by
    nlinarith only [hHone, sq_nonneg ((P.H N : ℝ) - 1)]
  have hFone := one_le_discrepancyNormFactor z
  have hFzero := discrepancyNormFactor_nonneg z
  have hFcommon : discrepancyNormFactor z ≤
      8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2 := by
    nlinarith only [hFone, mul_le_mul_of_nonneg_left hHsq hFzero]
  have hScommon : 8 * (P.H N : ℝ) ^ 2 ≤
      8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hFone (sq_nonneg (P.H N : ℝ))]
  have he1 : ‖4 * (z : ℚ_[2]) - smoothingMoment 0 0‖ ≤ discrepancyNormFactor z :=
    (le_max_left _ _).trans (le_max_right _ _)
  have he2 : ‖smoothingMoment 0 1‖ ≤ discrepancyNormFactor z :=
    (le_max_right _ _).trans (le_max_right _ _)
  by_cases h0 : t = 0
  · simp only [paramRawCoefficientVector, paramRawCoefficientScalar, h0, ite_eq_left, mul_one]
    have hs := (paramSmoothingColumn_norm_le P N r j hjH).trans
      (div_le_div_of_nonneg_right hScommon (by positivity :
        (0 : ℝ) ≤ (2 : ℝ) ^ P.C N))
    simpa only [zpow_neg, zpow_natCast, div_eq_mul_inv] using hs
  · have hu : u.val < P.C N := by
      simpa only [paramRawCoefficientIndex, ite_eq_right h0] using u.isLt
    by_cases h1 : t = 1
    · simp only [paramRawCoefficientVector, paramRawCoefficientScalar, h1, ite_true]
      rw [norm_mul]
      calc
        _ ≤ (2 : ℝ) ^ (1 - (u.val : ℤ)) *
            (‖4 * (z : ℚ_[2]) - smoothingMoment 0 0‖ *
              (2 : ℝ) ^ ((P.H N : ℤ) - 1 - u.val - j)) :=
          mul_le_mul (paramUnconvolvedP_entry_norm_le P N r u.val)
            (paramExceptionScalar_norm_le P z j hu) (norm_nonneg _) (by positivity)
        _ = ‖4 * (z : ℚ_[2]) - smoothingMoment 0 0‖ *
            (2 : ℝ) ^ (-(2 * (u.val : ℤ) + j - (P.H N : ℤ))) := by
          rw [mul_left_comm, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have he : (1 - (u.val : ℤ)) + ((P.H N : ℤ) - 1 - u.val - j) =
              -(2 * (u.val : ℤ) + j - (P.H N : ℤ)) := by ring
          rw [he]
        _ ≤ _ := mul_le_mul_of_nonneg_right (he1.trans hFcommon) (by positivity)
    · have hp : (2 : ℝ) ^ Nat.log 2 (P.H N) ≤ (P.H N : ℝ) + 1 := by
        exact_mod_cast Nat.pow_log_le_add_one 2 (P.H N)
      have hp' : (2 : ℝ) ^ Nat.log 2 (P.H N) ≤ 2 * (P.H N : ℝ) := by
        linarith only [hp, hHone]
      have hlog : 2 * (2 : ℝ) ^ (2 * Nat.log 2 (P.H N)) ≤ 8 * (P.H N : ℝ) ^ 2 := by
        have hp2 := mul_nonneg (sub_nonneg.mpr hp')
          (show 0 ≤ 2 * (P.H N : ℝ) + (2 : ℝ) ^ Nat.log 2 (P.H N) by positivity)
        rw [Nat.mul_comm 2 (Nat.log 2 (P.H N)), pow_mul]
        nlinarith only [hp2]
      have hBcommon : max ‖-smoothingMoment 0 1‖
          (2 * (2 : ℝ) ^ (2 * Nat.log 2 (P.H N))) ≤
          8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2 := by
        rw [norm_neg]
        exact max_le (he2.trans hFcommon) (hlog.trans hScommon)
      simp only [paramRawCoefficientVector, paramRawCoefficientScalar, h0, h1, ite_false]
      rw [norm_mul]
      calc
        _ ≤ (2 : ℝ) ^ (-(u.val : ℤ)) *
            (8 * discrepancyNormFactor z * (P.H N : ℝ) ^ 2) :=
          mul_le_mul (paramUnconvolvedD_entry_norm_le P N r u.val)
            ((paramBoundaryScalar_norm_le P hu hjH).trans hBcommon)
            (norm_nonneg _) (by positivity)
        _ = _ := mul_comm _ _

end

end CatalanCore.Uniform.Content.Generic.UR
