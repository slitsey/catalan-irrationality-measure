module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartLaurentB
public import CatalanCore.Uniform.Decay.Machine.Eval.BSeries
public import CatalanCore.Uniform.Decay.Machine.Eval.FixedInv

@[expose] public section

/-!# DF05 pw-assemble: the ball formula of the chart tail's finite part

From the Taylor-coefficient balls `Bb` of the body, the balls `τ*`, `1/τ*`, `log(1-t₁)` and the error radius:
the ball of `lauConst - Σ β_j/(j+1-q) - (a₀/e) log(1-t₁) + E`.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Finset

namespace BSeries

/-- Multiplication by `X^m` (a shift). -/
def shift (m : ℕ) (A : BSeries) : BSeries := ⟨List.replicate m FBall.zero ++ A.coeffs⟩

theorem len_shift (m : ℕ) (A : BSeries) : (shift m A).len = m + A.len := by simp [shift, len]

theorem shift_sound {S : ℕ} {A : BSeries} {a : ℕ → ℂ} (ha : A.Contains S a) (m : ℕ) :
    (shift m A).Contains S fun j => if m ≤ j then a (j - m) else 0 := by
  intro j hj
  rw [len_shift] at hj
  by_cases hmj : m ≤ j
  · have hjm : j - m < A.len := by omega
    have : (shift m A).get j = A.get (j - m) := by
      simp only [shift, get, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp; omega)]
      simp
    rw [this]
    show (A.get (j - m)).Contains S (if m ≤ j then a (j - m) else 0)
    rw [if_pos hmj]
    exact ha _ hjm
  · have : (shift m A).get j = FBall.zero := by
      simp only [shift, get, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_replicate, show j < m by omega]
    rw [this]
    show FBall.Contains S FBall.zero (if m ≤ j then a (j - m) else 0)
    rw [if_neg hmj]
    exact FBall.zero_sound S

end BSeries

/-- The ball of the finite-part formula (principal constants, analytic part, log gauge, error radius). -/
def tailFPBall (S q K e : ℕ) (Bb : BSeries) (tauS invTau lg : FBall) (errRad : ℕ) : FBall :=
  let principal := BSeries.bsum ((List.range (q - 1)).map fun i =>
    FBall.scaleDiv (i + 1) (FBall.mul S (Bb.get (q - 1 - (i + 1))) (FBall.pow S invTau (i + 1))))
  let analytic := FBall.neg (BSeries.bsum ((List.range (K - q)).map fun i =>
    FBall.scaleDiv (i + 1) (FBall.mul S (Bb.get (q + i)) (FBall.pow S tauS (i + 1)))))
  let logTerm := if q = 0 then FBall.zero else
    FBall.neg (FBall.scaleDiv e (FBall.mul S (Bb.get (q - 1)) lg))
  FBall.add (FBall.add (FBall.add principal analytic) logTerm) ⟨0, 0, errRad⟩

theorem tailFPBall_sound {S : ℕ} (hS : 0 < S) {q K e : ℕ} (he : 0 < e) (hqK : q ≤ K) {Bb : BSeries}
    (hlen : K ≤ Bb.len) {b : ℕ → ℂ} (hb : Bb.Contains S b) {tauS invTau lg : FBall} {τs lgv E : ℂ}
    (hτ : tauS.Contains S τs) (hinv : invTau.Contains S τs⁻¹) (hlg : lg.Contains S lgv) {errRad : ℕ}
    (hE : ‖E‖ ≤ (errRad : ℝ) / S) :
    (tailFPBall S q K e Bb tauS invTau lg errRad).Contains S
      (lauConst q (lauCoefA q b τs) - ∑ j ∈ Ico q K, lauBeta q b τs j / ((j + 1 - q : ℕ) : ℂ)
        - (lauLogCoeff q (lauCoefA q b τs) / e) * lgv + E) := by
  have hbj : ∀ j, j < K → (Bb.get j).Contains S (b j) := fun j hj => hb j (by omega)
  -- principal
  have hP : (BSeries.bsum ((List.range (q - 1)).map fun i =>
      FBall.scaleDiv (i + 1) (FBall.mul S (Bb.get (q - 1 - (i + 1))) (FBall.pow S invTau (i + 1))))).Contains S
      (lauConst q (lauCoefA q b τs)) := by
    have := BSeries.bsum_sound (S := S) (List.range (q - 1))
      (fun i => FBall.scaleDiv (i + 1) (FBall.mul S (Bb.get (q - 1 - (i + 1))) (FBall.pow S invTau (i + 1))))
      (fun i => b (q - 1 - (i + 1)) * (τs⁻¹) ^ (i + 1) / ((i + 1 : ℕ) : ℂ)) (fun i hi => by
        have hi' := List.mem_range.mp hi
        exact FBall.scaleDiv_sound hS (by omega)
          (FBall.mul_sound hS (hbj _ (by omega)) (FBall.pow_sound hS hinv _)))
    rw [BSeries.list_sum_range] at this
    have e1 : lauConst q (lauCoefA q b τs) =
        ∑ i ∈ Finset.range (q - 1), b (q - 1 - (i + 1)) * (τs⁻¹) ^ (i + 1) / ((i + 1 : ℕ) : ℂ) := by
      unfold lauConst
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold lauCoefA
      rw [add_comm 1 i, inv_pow]
    rw [e1]; exact this
  -- analytic
  have hA : (BSeries.bsum ((List.range (K - q)).map fun i =>
      FBall.scaleDiv (i + 1) (FBall.mul S (Bb.get (q + i)) (FBall.pow S tauS (i + 1))))).Contains S
      (∑ j ∈ Ico q K, lauBeta q b τs j / ((j + 1 - q : ℕ) : ℂ)) := by
    have := BSeries.bsum_sound (S := S) (List.range (K - q))
      (fun i => FBall.scaleDiv (i + 1) (FBall.mul S (Bb.get (q + i)) (FBall.pow S tauS (i + 1))))
      (fun i => b (q + i) * τs ^ (i + 1) / ((i + 1 : ℕ) : ℂ)) (fun i hi => by
        have hi' := List.mem_range.mp hi
        exact FBall.scaleDiv_sound hS (by omega)
          (FBall.mul_sound hS (hbj _ (by omega)) (FBall.pow_sound hS hτ _)))
    rw [BSeries.list_sum_range] at this
    have e1 : (∑ j ∈ Ico q K, lauBeta q b τs j / ((j + 1 - q : ℕ) : ℂ)) =
        ∑ i ∈ Finset.range (K - q), b (q + i) * τs ^ (i + 1) / ((i + 1 : ℕ) : ℂ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold lauBeta
      rw [show q + i + 1 - q = i + 1 by omega]
    rw [e1]; exact this
  -- log
  have hL : (if q = 0 then FBall.zero else
      FBall.neg (FBall.scaleDiv e (FBall.mul S (Bb.get (q - 1)) lg))).Contains S
      (-(lauLogCoeff q (lauCoefA q b τs) / e) * lgv) := by
    by_cases hq : q = 0
    · subst hq
      simp only [if_true, lauLogCoeff, lt_irrefl, if_false, zero_div, neg_zero, zero_mul]
      exact FBall.zero_sound S
    · rw [if_neg hq]
      have hq' : 0 < q := Nat.pos_of_ne_zero hq
      have h1 := FBall.neg_sound (FBall.scaleDiv_sound hS he
        (FBall.mul_sound hS (hbj (q - 1) (by omega)) hlg))
      have e1 : lauLogCoeff q (lauCoefA q b τs) = b (q - 1) := by
        simp [lauLogCoeff, hq', lauCoefA]
      rw [e1]
      have : -(b (q - 1) / (e : ℂ)) * lgv = -(b (q - 1) * lgv / (e : ℂ)) := by ring
      rw [this]; exact h1
  have hEb : (⟨0, 0, errRad⟩ : FBall).Contains S E := by
    unfold FBall.Contains
    have : (⟨0, 0, errRad⟩ : FBall).cen S = 0 := by apply Complex.ext <;> simp [FBall.cen]
    rw [this, sub_zero]; exact hE
  have := FBall.add_sound (FBall.add_sound (FBall.add_sound hP (FBall.neg_sound hA)) hL) hEb
  unfold tailFPBall
  convert this using 1
  ring


/-- An upper bound of the modulus of every point of the ball (`(l1 + rad)/S`). -/
def FBall.normUp (S : ℕ) (b : FBall) : ℚ := ((b.l1 + b.rad : ℕ) : ℚ) / S

theorem FBall.norm_le_normUp {S : ℕ} (hS : 0 < S) {b : FBall} {z : ℂ} (h : b.Contains S z) :
    ‖z‖ ≤ ((FBall.normUp S b : ℚ) : ℝ) := by
  have h1 := FBall.norm_cen_le hS b
  have h2 : ‖z‖ ≤ ‖b.cen S‖ + ‖z - b.cen S‖ := by
    calc ‖z‖ = ‖b.cen S + (z - b.cen S)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  unfold FBall.Contains at h
  have h3 : ((FBall.normUp S b : ℚ) : ℝ) = (b.l1 : ℝ) / S + (b.rad : ℝ) / S := by
    unfold FBall.normUp; push_cast; ring
  rw [h3]; linarith

/-- The error radius: `⌈S · 2 Mq / Rq^K · tq^(K+1-q) / (K-q+1)⌉`. -/
def tailErrRad (S q K : ℕ) (Mq Rq tq : ℚ) : ℕ :=
  ⌈(S : ℚ) * ((2 * Mq / Rq ^ K) * tq ^ (K + 1 - q) / ((K - q + 1 : ℕ) : ℚ))⌉₊

theorem tailErrRad_sound {S : ℕ} (hS : 0 < S) (q K : ℕ) (Mq Rq tq : ℚ) {rem nτ : ℝ} (hrem0 : 0 ≤ rem)
    (hnτ : 0 ≤ nτ) (hrem : rem ≤ ((2 * Mq / Rq ^ K : ℚ) : ℝ)) (hn : nτ ≤ (tq : ℝ)) :
    rem * nτ ^ (K + 1 - q) / ((K - q + 1 : ℕ) : ℝ) ≤ (tailErrRad S q K Mq Rq tq : ℝ) / S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hd : (0 : ℝ) < ((K - q + 1 : ℕ) : ℝ) := by positivity
  have h1 : rem * nτ ^ (K + 1 - q) ≤ ((2 * Mq / Rq ^ K : ℚ) : ℝ) * (tq : ℝ) ^ (K + 1 - q) :=
    mul_le_mul hrem (pow_le_pow_left₀ hnτ hn _) (by positivity) (le_trans hrem0 hrem)
  have h2 : rem * nτ ^ (K + 1 - q) / ((K - q + 1 : ℕ) : ℝ) ≤
      (((2 * Mq / Rq ^ K) * tq ^ (K + 1 - q) / ((K - q + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
    push_cast at h1 ⊢
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have h3 : (S : ℝ) * (((2 * Mq / Rq ^ K) * tq ^ (K + 1 - q) / ((K - q + 1 : ℕ) : ℚ) : ℚ) : ℝ) ≤
      (tailErrRad S q K Mq Rq tq : ℝ) := by
    have := Nat.le_ceil ((S : ℚ) * ((2 * Mq / Rq ^ K) * tq ^ (K + 1 - q) / ((K - q + 1 : ℕ) : ℚ)))
    unfold tailErrRad
    exact_mod_cast this
  rw [le_div_iff₀ hS']
  calc _ ≤ _ := mul_le_mul_of_nonneg_right h2 hS'.le
    _ = (S : ℝ) * _ := by ring
    _ ≤ _ := h3

end CatalanCore.Uniform.Decay.Machine.Eval
