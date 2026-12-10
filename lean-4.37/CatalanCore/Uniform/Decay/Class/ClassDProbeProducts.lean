module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class

open Finset Polynomial
open scoped BigOperators

/-- Absolute node Vandermonde. The order on labels counts each pair once. -/
noncomputable def absVand (x : ℕ → ℂ) (A : Finset ℕ) : ℝ :=
  ∏ i ∈ A, ∏ j ∈ A.filter (fun j => i < j), ‖x j - x i‖

/-- Norm of the node derivative product, with the node itself omitted. -/
noncomputable def nodeDerivAbs (x : ℕ → ℂ) (A : Finset ℕ) (t : ℕ) : ℝ :=
  ∏ j ∈ A.erase t, ‖x t - x j‖

noncomputable def nodePolynomial (x : ℕ → ℂ) (A : Finset ℕ) : ℂ[X] :=
  ∏ j ∈ A, (Polynomial.X - Polynomial.C (x j))

theorem nodePolynomial_erase_mul (x : ℕ → ℂ) (A : Finset ℕ) {t : ℕ}
    (ht : t ∈ A) :
    nodePolynomial x (A.erase t) * (Polynomial.X - Polynomial.C (x t)) =
      nodePolynomial x A :=
  Finset.prod_erase_mul A (fun j => Polynomial.X - Polynomial.C (x j)) ht

theorem norm_nodePolynomial_derivative_eval (x : ℕ → ℂ) (A : Finset ℕ)
    {t : ℕ} (ht : t ∈ A) :
    ‖(nodePolynomial x A).derivative.eval (x t)‖ = nodeDerivAbs x A t := by
  rw [← nodePolynomial_erase_mul x A ht, Polynomial.derivative_mul]
  simp [nodePolynomial, nodeDerivAbs, Polynomial.eval_prod, norm_prod]

private theorem absVand_insert (x : ℕ → ℂ) (A : Finset ℕ) (t : ℕ) (ht : t ∉ A) :
    absVand x (insert t A) =
      absVand x A * (∏ j ∈ A, ‖x t - x j‖) := by
  unfold absVand
  rw [Finset.prod_insert ht]
  have hfirst : (insert t A).filter (fun j => t < j) = A.filter (fun j => t < j) := by
    ext j
    by_cases h : j = t <;> simp [h, ht]
  rw [hfirst]
  have hinner (i : ℕ) (_ : i ∈ A) :
      (∏ j ∈ (insert t A).filter (fun j => i < j), ‖x j - x i‖) =
        (∏ j ∈ A.filter (fun j => i < j), ‖x j - x i‖) *
          (if i < t then ‖x t - x i‖ else 1) := by
    by_cases h : i < t
    · have he : (insert t A).filter (fun j => i < j) = insert t (A.filter (fun j => i < j)) := by
        ext j
        by_cases hj : j = t <;> simp [hj, h]
      rw [he, Finset.prod_insert (fun hm => ht (Finset.mem_filter.mp hm).1), if_pos h, mul_comm]
    · have he : (insert t A).filter (fun j => i < j) = A.filter (fun j => i < j) := by
        ext j
        by_cases hj : j = t <;> simp [hj, h]
      simp [he, h]
  rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]
  have hg :
      (∏ j ∈ A.filter (fun j => t < j), ‖x j - x t‖) =
        ∏ j ∈ A.filter (fun j => ¬j < t), ‖x t - x j‖ := by
    have he : A.filter (fun j => t < j) = A.filter (fun j => ¬j < t) := by
      ext j
      simp only [Finset.mem_filter]
      exact and_congr_right fun hj =>
        ⟨fun h => not_lt_of_gt h, fun h => lt_of_le_of_ne (Nat.le_of_not_gt h)
          (fun he => ht (he.symm ▸ hj))⟩
    rw [he]
    exact Finset.prod_congr rfl fun j _ => norm_sub_rev _ _
  have hf :
      (∏ j ∈ A, if j < t then ‖x t - x j‖ else 1) =
        ∏ j ∈ A.filter (fun j => j < t), ‖x t - x j‖ :=
    (Finset.prod_filter (s := A) (fun j => j < t) (fun j => ‖x t - x j‖)).symm
  have hpart :
      (∏ j ∈ A.filter (fun j => j < t), ‖x t - x j‖) *
          (∏ j ∈ A.filter (fun j => ¬j < t), ‖x t - x j‖) =
        ∏ j ∈ A, ‖x t - x j‖ :=
    Finset.prod_filter_mul_prod_filter_not A (fun j => j < t) (fun j => ‖x t - x j‖)
  rw [hg, hf, ← hpart]
  ring

private theorem probe_product (x : ℕ → ℂ) (A S : Finset ℕ) (hS : S ⊆ A) :
    absVand x (A \ S) * (∏ t ∈ S, nodeDerivAbs x A t) =
      absVand x A * absVand x S := by
  induction S using Finset.induction_on with
  | empty => simp [absVand]
  | @insert t S ht ih =>
    have hSA : S ⊆ A := fun j hj => hS (Finset.mem_insert_of_mem hj)
    have htA : t ∈ A := hS (Finset.mem_insert_self t S)
    have htAS : t ∈ A \ S := Finset.mem_sdiff.mpr ⟨htA, ht⟩
    have hdiff : A \ insert t S = (A \ S).erase t := by
      ext j
      simp [and_assoc, and_left_comm]
    have hrestore : insert t ((A \ S).erase t) = A \ S := Finset.insert_erase htAS
    have hv := (absVand_insert x ((A \ S).erase t) t (Finset.notMem_erase t _)).symm
    rw [hrestore] at hv
    have hsplit : A.erase t = ((A \ S).erase t) ∪ S := by
      ext j
      by_cases hj : j ∈ S
      · have hne : j ≠ t := fun he => ht (he ▸ hj)
        simp [hj, hSA hj, hne]
      · simp [hj]
    have hd : Disjoint ((A \ S).erase t) S :=
      Finset.disjoint_left.mpr fun j hj hjS =>
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj)).2 hjS
    have hderiv : nodeDerivAbs x A t =
        (∏ j ∈ (A \ S).erase t, ‖x t - x j‖) * (∏ j ∈ S, ‖x t - x j‖) := by
      rw [nodeDerivAbs, hsplit, Finset.prod_union hd]
    rw [hdiff, Finset.prod_insert ht, hderiv, absVand_insert x S t ht]
    calc _ = (absVand x ((A \ S).erase t) *
              (∏ j ∈ (A \ S).erase t, ‖x t - x j‖)) *
            (∏ j ∈ S, nodeDerivAbs x A j) * (∏ j ∈ S, ‖x t - x j‖) := by ring
      _ = _ := by rw [hv, ih hSA, mul_assoc]

/-- Paired deletion restores the two node Vandermondes by the derivative
weights at exactly the chosen common nodes. -/
theorem paired_probe_vandermonde (x : ℕ → ℂ) (R C S : Finset ℕ)
    (hR : S ⊆ R) (hC : S ⊆ C) :
    absVand x (R \ S) * absVand x (C \ S) *
        (∏ t ∈ S, nodeDerivAbs x R t * nodeDerivAbs x C t) =
      absVand x R * absVand x C * absVand x S ^ 2 := by
  rw [Finset.prod_mul_distrib]
  calc _ = (absVand x (R \ S) * (∏ t ∈ S, nodeDerivAbs x R t)) *
          (absVand x (C \ S) * (∏ t ∈ S, nodeDerivAbs x C t)) := by ring
    _ = _ := by rw [probe_product x R S hR, probe_product x C S hC]; ring

theorem nodeProduct_sdiff_mul (x : ℕ → ℂ) (A S : Finset ℕ) (hS : S ⊆ A) (z : ℂ) :
    (∏ j ∈ A \ S, ‖z - x j‖) * (∏ j ∈ S, ‖z - x j‖) = ∏ j ∈ A, ‖z - x j‖ := by
  rw [← Finset.prod_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hS]

/-- Restores the full denominators at every ordinary point. Each restored
paired node contributes its two ordinary–probe distance factors. The cleared
identity also holds when a distance vanishes. -/
theorem paired_probe_mixed_products {ι : Type*} (z : ι → ℂ) (I : Finset ι)
    (x : ℕ → ℂ) (R C S : Finset ℕ) (hR : S ⊆ R) (hC : S ⊆ C) :
    (∏ i ∈ I, (∏ j ∈ R \ S, ‖z i - x j‖) * (∏ j ∈ C \ S, ‖z i - x j‖)) *
        (∏ i ∈ I, ∏ t ∈ S, ‖z i - x t‖) ^ 2 =
      ∏ i ∈ I, (∏ j ∈ R, ‖z i - x j‖) * (∏ j ∈ C, ‖z i - x j‖) := by
  rw [pow_two, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  calc
    _ = ((∏ j ∈ R \ S, ‖z i - x j‖) * (∏ t ∈ S, ‖z i - x t‖)) *
        ((∏ j ∈ C \ S, ‖z i - x j‖) * (∏ t ∈ S, ‖z i - x t‖)) := by ring
    _ = _ := by rw [nodeProduct_sdiff_mul x R S hR, nodeProduct_sdiff_mul x C S hC]

theorem absVand_pos {x : ℕ → ℂ} (hx : Function.Injective x) (A : Finset ℕ) :
    0 < absVand x A := by
  unfold absVand
  refine Finset.prod_pos fun a _ => Finset.prod_pos fun b hb => ?_
  exact norm_pos_iff.mpr (sub_ne_zero.mpr fun he =>
    (Finset.mem_filter.mp hb).2.ne (hx he).symm)

theorem nodeDerivAbs_pos {x : ℕ → ℂ} (hx : Function.Injective x) (A : Finset ℕ) (t : ℕ) :
    0 < nodeDerivAbs x A t := by
  refine Finset.prod_pos fun b hb => norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
  intro he
  exact (Finset.mem_erase.mp hb).1 (hx he).symm

theorem log_nodeDerivAbs {x : ℕ → ℂ} (hx : Function.Injective x) (A : Finset ℕ) (t : ℕ) :
    Real.log (nodeDerivAbs x A t) = ∑ b ∈ A, Real.log ‖x t - x b‖ := by
  unfold nodeDerivAbs
  rw [Real.log_prod (fun b hb => norm_ne_zero_iff.mpr (sub_ne_zero.mpr
    (fun he => (Finset.mem_erase.mp hb).1 (hx he).symm)))]
  by_cases ht : t ∈ A
  · rw [← Finset.sum_erase_add _ _ ht]
    simp
  · rw [Finset.erase_eq_of_notMem ht]

/-- Each off-diagonal pair contributes exactly twice to the node log sum. -/
theorem two_log_absVand {x : ℕ → ℂ} (hx : Function.Injective x) (A : Finset ℕ) :
    2 * Real.log (absVand x A) = ∑ a ∈ A, ∑ b ∈ A, Real.log ‖x a - x b‖ := by
  let l : ℕ → ℕ → ℝ := fun a b => Real.log ‖x a - x b‖
  have hl (a b : ℕ) : l a b = l b a := by simp only [l, norm_sub_rev]
  have hv : Real.log (absVand x A) = ∑ a ∈ A, ∑ b ∈ A, (if a < b then l a b else 0) := by
    unfold absVand
    rw [Real.log_prod (fun a _ => (Finset.prod_pos fun b hb =>
      norm_pos_iff.mpr (sub_ne_zero.mpr fun he =>
        (Finset.mem_filter.mp hb).2.ne (hx he).symm)).ne')]
    apply Finset.sum_congr rfl
    intro a _
    rw [Real.log_prod (fun b hb => norm_ne_zero_iff.mpr (sub_ne_zero.mpr
      (fun he => (Finset.mem_filter.mp hb).2.ne (hx he).symm)))]
    rw [Finset.sum_filter]
    simp only [l, norm_sub_rev]
  have hsum : (∑ a ∈ A, ∑ b ∈ A, l a b) =
      (∑ a ∈ A, ∑ b ∈ A, (if a < b then l a b else 0)) +
        ∑ a ∈ A, ∑ b ∈ A, (if b < a then l a b else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with h | h | h
    · simp [h, not_lt_of_gt h]
    · subst b
      simp [l]
    · simp [h, not_lt_of_gt h]
  have hswap : (∑ a ∈ A, ∑ b ∈ A, (if b < a then l a b else 0)) =
      ∑ a ∈ A, ∑ b ∈ A, (if a < b then l a b else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hl b a]
  change 2 * Real.log (absVand x A) = ∑ a ∈ A, ∑ b ∈ A, l a b
  rw [hv, hsum, hswap, two_mul]

/-- Deleting a bounded set changes a one-body log sum by at most one
copy of the uniform pointwise error per deleted element. -/
theorem abs_sum_sdiff_sub_sum (A S : Finset ℕ) (hS : S ⊆ A) (g : ℕ → ℝ)
    (E : ℝ) (hg : ∀ j ∈ S, |g j| ≤ E) :
    |(∑ j ∈ A \ S, g j) - ∑ j ∈ A, g j| ≤ S.card * E := by
  have hsplit : (∑ j ∈ A \ S, g j) + ∑ j ∈ S, g j = ∑ j ∈ A, g j := by
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hS]
  have he : (∑ j ∈ A \ S, g j) - ∑ j ∈ A, g j = -(∑ j ∈ S, g j) := by linarith
  rw [he, abs_neg]
  exact (Finset.abs_sum_le_sum_abs g S).trans (by simpa using Finset.sum_le_sum hg)

theorem abs_double_sum_sdiff_sub_sum (A S : Finset ℕ) (hS : S ⊆ A) (g : ℕ → ℕ → ℝ)
    (E : ℝ) (hE : 0 ≤ E) (hg : ∀ a ∈ A, ∀ b ∈ A, |g a b| ≤ E) :
    |(∑ a ∈ A \ S, ∑ b ∈ A \ S, g a b) - ∑ a ∈ A, ∑ b ∈ A, g a b| ≤
      2 * (A.card : ℝ) * S.card * E := by
  let B := A \ S
  have hAB : B ⊆ A := Finset.sdiff_subset
  have hB : (B.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hAB
  have hleft : |(∑ a ∈ B, ∑ b ∈ B, g a b) - ∑ a ∈ B, ∑ b ∈ A, g a b| ≤
      (B.card : ℝ) * (S.card * E) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum fun a ha =>
      abs_sum_sdiff_sub_sum A S hS (g a) E (fun b hb => hg a (hAB ha) b (hS hb))).trans_eq
      (by simp [nsmul_eq_mul])
  have hright : |(∑ a ∈ B, ∑ b ∈ A, g a b) - ∑ a ∈ A, ∑ b ∈ A, g a b| ≤
      (S.card : ℝ) * (A.card * E) := by
    apply abs_sum_sdiff_sub_sum A S hS
    intro a ha
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun b hb => hg a (hS ha) b hb).trans_eq (by simp [nsmul_eq_mul]))
  have htotal := (abs_sub_le (∑ a ∈ B, ∑ b ∈ B, g a b)
    (∑ a ∈ B, ∑ b ∈ A, g a b) (∑ a ∈ A, ∑ b ∈ A, g a b)).trans
      (add_le_add hleft hright)
  have hmul := mul_le_mul_of_nonneg_right hB
    (mul_nonneg (Nat.cast_nonneg S.card) hE)
  exact htotal.trans (by nlinarith)

end CatalanCore.Uniform.Decay.Class
