module

public import CatalanCore.Uniform.Content.Generic.UR.DensityReadoff
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Density bridge (2): the pooled counts of the classes against the type weights

If the classes of the sector fall into types `s : ι` with a common rung list `Lst s` (the shape of the datum
determines `classRungs`, `UREntry.inv`), the pooled count is `Σ_s cnt_s · rcnt (Lst s) w` (`readN_types`) and,
when `|cnt_s - n W_s| ≤ 2` (`UR/DensityLabels.label_count`: the labels of a type fill an interval), it is within
`2 Σ_s rcnt (Lst s) w` of `n Σ_s W_s rcnt (Lst s) w` plus the contribution of the `O(1)` classes outside the
type partition (`readN_close`).  This is the hypothesis `hd` of `readoff_ladder_close` (`ε = O(u)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

namespace CatalanCore.Uniform.Content.Generic.UR

section Types

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The number of labels of `R` of type `s`. -/
def typeCnt (R : Finset ℤ) (τ : ℤ → ι) (s : ι) : ℕ := (R.filter fun r => τ r = s).card

lemma sum_rcnt_types (R : Finset ℤ) (τ : ℤ → ι) (Lst : ι → List ℤ) (w : ℤ) :
    ∑ r ∈ R, rcnt (Lst (τ r)) w = ∑ s, typeCnt R τ s * rcnt (Lst s) w := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := τ) (t := Finset.univ) (fun r _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [typeCnt, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [(Finset.mem_filter.mp hr).2]

lemma sum_rsum_types (R : Finset ℤ) (τ : ℤ → ι) (Lst : ι → List ℤ) (w : ℤ) :
    ∑ r ∈ R, rsum (Lst (τ r)) w = ∑ s, (typeCnt R τ s : ℤ) * rsum (Lst s) w := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := τ) (t := Finset.univ) (fun r _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [typeCnt, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [(Finset.mem_filter.mp hr).2]
  ring

/-- **The pooled count against the weights.**  `R₁ ⊆ classLabels` are the classes with a type, `X` the others
(each with `rcnt ≤ B`, at most `cX` of them), `inf` the count of `∞` (`≤ B'`). -/
theorem readN_close {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
    (T : List (UREntry v)) (TI : List (InfEntry v)) (kind : InfKind K) (F : NodeFamily) (n p h : ℕ)
    (R₁ : Finset ℤ) (hR₁ : R₁ ⊆ classLabels F p) (τ : ℤ → ι) (Lst : ι → List ℤ)
    (hτ : ∀ r ∈ R₁, classRungs T F n p h r = Lst (τ r)) (W : ι → ℝ)
    (hW : ∀ s, |(typeCnt R₁ τ s : ℝ) - n * W s| ≤ 2) (w : ℤ) {B B' : ℝ} (cX : ℕ)
    (hX : ∀ r ∈ classLabels F p \ R₁, (rcnt (classRungs T F n p h r) w : ℝ) ≤ B)
    (hXc : (classLabels F p \ R₁).card ≤ cX)
    (hinf : (rcnt (readInfRungs TI kind F n p h) w : ℝ) ≤ B') (hB : 0 ≤ B) (hB' : 0 ≤ B') :
    |(readN T TI kind F n p h w : ℝ) - n * ∑ s, W s * rcnt (Lst s) w| ≤
      2 * ∑ s, (rcnt (Lst s) w : ℝ) + cX * B + B' := by
  have hsum : ∑ r ∈ classLabels F p, (rcnt (classRungs T F n p h r) w : ℝ) =
      ∑ r ∈ R₁, (rcnt (classRungs T F n p h r) w : ℝ) +
        ∑ r ∈ classLabels F p \ R₁, (rcnt (classRungs T F n p h r) w : ℝ) := by
    rw [← Finset.sum_sdiff hR₁]; ring
  have hR1 : ∑ r ∈ R₁, (rcnt (classRungs T F n p h r) w : ℝ) =
      ∑ s, (typeCnt R₁ τ s : ℝ) * rcnt (Lst s) w := by
    have := sum_rcnt_types R₁ τ Lst w
    have h2 : ∑ r ∈ R₁, rcnt (classRungs T F n p h r) w = ∑ r ∈ R₁, rcnt (Lst (τ r)) w :=
      Finset.sum_congr rfl fun r hr => by rw [hτ r hr]
    rw [← h2] at this
    exact_mod_cast this
  have hN : (readN T TI kind F n p h w : ℝ) = (rcnt (readInfRungs TI kind F n p h) w : ℝ) +
      ∑ s, (typeCnt R₁ τ s : ℝ) * rcnt (Lst s) w +
        ∑ r ∈ classLabels F p \ R₁, (rcnt (classRungs T F n p h r) w : ℝ) := by
    unfold readN
    push_cast
    rw [hsum, hR1]; ring
  have hXs : ∑ r ∈ classLabels F p \ R₁, (rcnt (classRungs T F n p h r) w : ℝ) ≤ cX * B := by
    calc _ ≤ ∑ r ∈ classLabels F p \ R₁, B := Finset.sum_le_sum hX
      _ = ((classLabels F p \ R₁).card : ℝ) * B := by simp
      _ ≤ cX * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hXc) hB
  have hX0 : 0 ≤ ∑ r ∈ classLabels F p \ R₁, (rcnt (classRungs T F n p h r) w : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hmain : |∑ s, ((typeCnt R₁ τ s : ℝ) - n * W s) * rcnt (Lst s) w| ≤ 2 * ∑ s, (rcnt (Lst s) w : ℝ) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (rcnt (Lst s) w))]
    exact mul_le_mul_of_nonneg_right (hW s) (Nat.cast_nonneg _)
  have hexp : (readN T TI kind F n p h w : ℝ) - n * ∑ s, W s * rcnt (Lst s) w =
      (rcnt (readInfRungs TI kind F n p h) w : ℝ) +
        ∑ s, ((typeCnt R₁ τ s : ℝ) - n * W s) * rcnt (Lst s) w +
        ∑ r ∈ classLabels F p \ R₁, (rcnt (classRungs T F n p h r) w : ℝ) := by
    rw [hN, Finset.mul_sum]
    have : ∑ s, ((typeCnt R₁ τ s : ℝ) - n * W s) * rcnt (Lst s) w =
        ∑ s, (typeCnt R₁ τ s : ℝ) * rcnt (Lst s) w - ∑ s, (n : ℝ) * (W s * rcnt (Lst s) w) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [this]; ring
  rw [hexp]
  have h0 : (0 : ℝ) ≤ (rcnt (readInfRungs TI kind F n p h) w : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at hmain ⊢
  constructor <;> linarith [hmain.1, hmain.2]

end Types

end CatalanCore.Uniform.Content.Generic.UR
