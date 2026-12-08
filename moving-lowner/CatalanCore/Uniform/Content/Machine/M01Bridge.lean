module

public import CatalanCore.Uniform.Content.Generic.MasterContentRow
public import CatalanCore.Uniform.Content.Generic.UR.MasterFormulaContent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! CS12. -/

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Finset
open scoped Polynomial Topology

noncomputable def contentTailFamily (scale : ℕ → ℕ) (N0 : ℕ) (center : ℝ)
    (Q : ℕ → ℚ[X]) : PolyFamily where
  const := center
  ι := ℕ
  Adm := fun i => N0 ≤ scale i
  deg := fun i => (Q i).natDegree
  Q := Q

private theorem window_prime {X : ℝ} (hX : 0 < X) (n p : ℕ)
    (hp : p ∈ primeWindow X⁻¹ n) : p.Prime :=
  ((mem_primeWindow (inv_pos.mpr hX) n p).mp hp).1

/-- Proof-only multiplier on the zero polynomial: its signed cost can be negative. -/
private noncomputable def zeroMultiplier (n : ℕ) (Lambda : ℝ) : ℚ :=
  ((2 : ℚ) ^ (⌊-Lambda / Real.log 2⌋ : ℤ)) ^ (n ^ 2)

private theorem zeroMultiplier_pos (n : ℕ) (Lambda : ℝ) :
    0 < zeroMultiplier n Lambda :=
  pow_pos (zpow_pos (by norm_num) _) _

private theorem zeroMultiplier_log_le (n : ℕ) (Lambda : ℝ) :
    Real.log (zeroMultiplier n Lambda : ℝ) ≤ -Lambda * (n : ℝ) ^ 2 := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hFloor : (⌊-Lambda / Real.log 2⌋ : ℝ) * Real.log 2 ≤ -Lambda := by
    calc
      _ ≤ (-Lambda / Real.log 2) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (Int.floor_le _) hLog.le
      _ = _ := div_mul_cancel₀ _ hLog.ne'
  unfold zeroMultiplier
  rw [Rat.cast_pow, Rat.cast_zpow, Real.log_pow, Real.log_zpow]
  simp only [Rat.cast_ofNat, Nat.cast_pow]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left hFloor (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 2)

private noncomputable def memberMultiplier (V : ℕ → ℕ → WithTop ℤ) (X : ℝ)
    (n : ℕ) (Lambda : ℝ) (Q : ℚ[X]) : ℚ :=
  if Q = 0 then zeroMultiplier n Lambda
  else signedContentMultiplier (primeWindow X⁻¹ n) (fun p => (V n p).untopD 0)

private theorem memberMultiplier_pos (V : ℕ → ℕ → WithTop ℤ) {X : ℝ} (hX : 0 < X)
    (n : ℕ) (Lambda : ℝ) (Q : ℚ[X]) : 0 < memberMultiplier V X n Lambda Q := by
  unfold memberMultiplier
  split_ifs
  · exact zeroMultiplier_pos _ _
  · exact signedContentMultiplier_pos _ _ (window_prime hX n)

private theorem memberMultiplier_integral (V : ℕ → ℕ → WithTop ℤ) {X : ℝ}
    (hX : 0 < X) (n : ℕ) (Lambda : ℝ) (Q : ℚ[X]) (j : ℕ)
    (hScore : ∀ p, p.Prime → Q.coeff j ≠ 0 →
      V n p ≤ (padicValRat p (Q.coeff j) : WithTop ℤ))
    (hExterior : ∀ (p : ℕ), p.Prime → (n : ℝ) * X < p → (0 : WithTop ℤ) ≤ V n p) :
    ∃ z : ℤ, memberMultiplier V X n Lambda Q * Q.coeff j = z := by
  by_cases hQ : Q = 0
  · exact ⟨0, by simp [hQ]⟩
  rw [memberMultiplier, if_neg hQ]
  refine signedContentMultiplier_integral _ _ _ (window_prime hX n) ?_
  intro p hp hj
  have hs := hScore p hp hj
  by_cases hw : p ∈ primeWindow X⁻¹ n
  · rw [if_pos hw]
    cases he : V n p using WithTop.recTopCoe with
    | top =>
        rw [he] at hs
        exact (WithTop.not_top_le_coe _ hs).elim
    | coe z =>
        simpa only [he, WithTop.untopD_coe] using WithTop.coe_le_coe.mp (he ▸ hs)
  · rw [if_neg hw]
    have hout : (n : ℝ) * X < p := lt_of_not_ge fun hle =>
      hw ((mem_primeWindow (inv_pos.mpr hX) n p).mpr
        ⟨hp, by simpa only [div_inv_eq_mul] using hle⟩)
    exact WithTop.coe_le_coe.mp ((hExterior p hp hout).trans hs)

private theorem content_upper (V : ℕ → WithTop ℤ) (W : Finset ℕ) (n : ℕ)
    (hW : ∀ p ∈ W, p.Prime) (hfinite : ∀ p ∈ W, V p ≠ ⊤) :
    masterIntContent V W 0 n ≤
      (((-Real.log (signedContentMultiplier W (fun p => (V p).untopD 0) : ℝ)) /
        (n : ℝ)^2 : ℝ) : EReal) := by
  rw [log_signedContentMultiplier _ _ hW, neg_neg]
  unfold masterIntContent masterContent
  simp only [Function.comp_apply, Rat.cast_zero, zero_mul, EReal.coe_zero, add_zero,
    EReal.coe_div, EReal.coe_finsetSum]
  apply EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (sq_nonneg _))
  refine Finset.sum_le_sum fun p hp => ?_
  rw [EReal.coe_mul]
  have hval : valE (intValQ (V p)) ≤ ((((V p).untopD 0 : ℤ) : ℝ) : EReal) := by
    cases he : V p using WithTop.recTopCoe with
    | top => exact (hfinite p hp he).elim
    | coe z => simpa only [WithTop.untopD_coe, valE_int] using (le_rfl : (((z : ℝ) : EReal)) ≤ ((z : ℝ) : EReal))
  exact mul_le_mul_of_nonneg_right hval
    (EReal.coe_nonneg.mpr (Real.log_natCast_nonneg p))

private theorem multiplier_log_eventually (scale : ℕ → ℕ)
    (hscale : Tendsto scale atTop atTop) (V : ℕ → ℕ → WithTop ℤ)
    {X : ℝ} (hX : 0 < X) (N0 : ℕ) (Q : ℕ → ℚ[X])
    (hScore : ∀ i, N0 ≤ scale i → ∀ p, p.Prime → ∀ j,
      (Q i).coeff j ≠ 0 → V (scale i) p ≤ (padicValRat p ((Q i).coeff j) : WithTop ℤ))
    (Lambda : ℝ)
    (hContent : (Lambda : EReal) ≤ liminf (fun i : ℕ =>
      masterIntContent (V (scale i)) (primeWindow X⁻¹ (scale i)) 0 (scale i)) atTop)
    (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ i in atTop, Real.log (memberMultiplier V X (scale i) Lambda (Q i) : ℝ) ≤
      (-Lambda + eps) * (scale i : ℝ)^2 := by
  have hlt : ((Lambda - eps : ℝ) : EReal) < (Lambda : EReal) :=
    EReal.coe_lt_coe_iff.mpr (sub_lt_self _ heps)
  have hLarge := hscale.eventually (eventually_ge_atTop (max 1 N0))
  have hLower := eventually_lt_of_lt_liminf (hlt.trans_le hContent)
  filter_upwards [hLarge, hLower] with i hi hLower
  by_cases hQ : Q i = 0
  · rw [memberMultiplier, if_pos hQ]
    exact (zeroMultiplier_log_le _ _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right heps.le) (sq_nonneg _))
  have hN0 : N0 ≤ scale i := (le_max_right _ _).trans hi
  have hN : 0 < scale i := (show 1 ≤ scale i from (le_max_left _ _).trans hi)
  have hCoeff : ∃ j, (Q i).coeff j ≠ 0 := by
    by_contra! h
    exact hQ (Polynomial.ext fun j => (h j).trans (Polynomial.coeff_zero j).symm)
  obtain ⟨j, hj⟩ := hCoeff
  have hFinite (p : ℕ) (hp : p ∈ primeWindow X⁻¹ (scale i)) : V (scale i) p ≠ ⊤ := by
    intro hTop
    have hs := hScore i hN0 p (window_prime hX (scale i) p hp) j hj
    rw [hTop] at hs
    exact WithTop.not_top_le_coe _ hs
  have hUpper := content_upper (V (scale i)) (primeWindow X⁻¹ (scale i)) (scale i)
    (window_prime hX (scale i)) hFinite
  have hBound := EReal.coe_le_coe_iff.mp (hLower.le.trans hUpper)
  have hPow : 0 < (scale i : ℝ)^2 := pow_pos (by exact_mod_cast hN) 2
  have hCross := (le_div_iff₀ hPow).mp hBound
  rw [memberMultiplier, if_neg hQ]
  nlinarith only [hCross]

/-- The approved native window-to-M01 bridge, with the canonical physical tail made explicit. -/
theorem content_to_m01 (scale : ℕ → ℕ)
    (hscale : Tendsto scale atTop atTop)
    (V : ℕ → ℕ → WithTop ℤ) (X : ℝ) (hX : 0 < X)
    (N0 : ℕ) (center : ℝ) (Q : ℕ → ℚ[X])
    (hScore : ∀ i, N0 ≤ scale i → ∀ p, p.Prime → ∀ j,
      (Q i).coeff j ≠ 0 →
      V (scale i) p ≤ (padicValRat p ((Q i).coeff j) : WithTop ℤ))
    (hExterior : ∀ i, N0 ≤ scale i → ∀ (p : ℕ), p.Prime →
      (scale i : ℝ) * X < p → (0 : WithTop ℤ) ≤ V (scale i) p)
    (Lambda : ℝ)
    (hContent : (Lambda : EReal) ≤ liminf (fun i : ℕ =>
      masterIntContent (V (scale i)) (primeWindow X⁻¹ (scale i)) 0 (scale i)) atTop)
    {Decay rho mu a b : ℝ}
    (hDecay : HasScaledDecayD (contentTailFamily scale N0 center Q) scale 2 Decay rho)
    (hNV : NVWindow (contentTailFamily scale N0 center Q) scale mu a b) :
    ∃ c : ℕ → ℚ,
      (∀ i, N0 ≤ scale i → 0 < c i) ∧
      (∀ i, N0 ≤ scale i → ∀ j, ∃ z : ℤ, c i * (Q i).coeff j = z) ∧
      (∀ i, N0 ≤ scale i → Q i ≠ 0 →
        c i = signedContentMultiplier (primeWindow X⁻¹ (scale i))
          (fun p => (V (scale i) p).untopD 0)) ∧
      (∀ eps > 0, ∃ R : ℕ, ∀ i, N0 ≤ scale i → R ≤ scale i →
        Real.log (c i : ℝ) ≤ (-Lambda + eps) * (scale i : ℝ)^2) ∧
      HasScaledContentD (rescaleContentFamily (contentTailFamily scale N0 center Q) c) scale 2 0 ∧
      HasScaledDecayD (rescaleContentFamily (contentTailFamily scale N0 center Q) c)
        scale 2 (Decay + Lambda) rho ∧
      NVWindow (rescaleContentFamily (contentTailFamily scale N0 center Q) c) scale mu a b := by
  let Fam := contentTailFamily scale N0 center Q
  let c : ℕ → ℚ := fun i => memberMultiplier V X (scale i) Lambda (Q i)
  have hpos : ∀ i, N0 ≤ scale i → 0 < c i := fun i _ => memberMultiplier_pos V hX _ _ _
  have hint : ∀ i, N0 ≤ scale i → ∀ j, ∃ z : ℤ, c i * (Q i).coeff j = z := by
    intro i hi j
    exact memberMultiplier_integral V hX _ _ _ j (fun p hp hj => hScore i hi p hp j hj)
      (fun p hp hout => hExterior i hi p hp hout)
  have hlog : ∀ eps > 0, ∃ R : ℕ, ∀ i, N0 ≤ scale i → R ≤ scale i →
      Real.log (c i : ℝ) ≤ (-Lambda + eps) * (scale i : ℝ)^2 := by
    intro eps heps
    have hEvt := multiplier_log_eventually scale hscale V hX N0 Q hScore Lambda hContent eps heps
    obtain ⟨i0, hi0⟩ := eventually_atTop.mp hEvt
    let R := (Finset.range i0).sup scale + 1
    refine ⟨R, fun i _ hi => hi0 i ?_⟩
    by_contra hSmall
    have hMem : i ∈ Finset.range i0 := Finset.mem_range.mpr (lt_of_not_ge hSmall)
    have hSup : scale i ≤ (Finset.range i0).sup scale := Finset.le_sup hMem
    change (Finset.range i0).sup scale + 1 ≤ scale i at hi
    omega
  have hM := rescaleContentFamily_m01 Fam scale 2 c
    (Λ := -Lambda) (D := Decay) (ρ := rho) (μ := mu) (a := a) (b := b)
    (fun i hi => hpos i hi) (fun _ _ => le_rfl) (fun i hi j => hint i hi j)
    hlog hDecay hNV
  refine ⟨c, hpos, hint, ?_, hlog, ?_⟩
  · intro i _ hi
    exact if_neg hi
  · simpa only [sub_neg_eq_add] using hM

#print axioms content_to_m01

end CatalanCore.Uniform.Content.Generic.UR
