module

public import CatalanCore.Uniform.Content.Generic.UR.IntegrationPrimes
public import Mathlib.Data.EReal.BigOperators

@[expose] public section

/-! Common finite-prime content in C02, including vanishing determinants. -/
namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Finset

/-- The order-preserving inclusion of a rational determinant valuation. -/
noncomputable def valE : WithTop ℚ → EReal
  | ⊤ => ⊤
  | (m : ℚ) => ((m : ℝ) : EReal)

@[simp] theorem valE_top : valE ⊤ = ⊤ := rfl

@[simp] theorem valE_coe (m : ℚ) : valE (m : WithTop ℚ) = ((m : ℝ) : EReal) := rfl

theorem valE_monotone : Monotone valE := by
  intro a b h
  cases b using WithTop.recTopCoe with
  | top => exact le_top
  | coe b =>
    cases a using WithTop.recTopCoe with
    | top => exact False.elim (WithTop.not_top_le_coe b h)
    | coe a =>
      rw [valE_coe, valE_coe, EReal.coe_le_coe_iff]
      exact_mod_cast WithTop.coe_le_coe.mp h

def intValQ : WithTop ℤ → WithTop ℚ :=
  WithTop.map fun k : ℤ ↦ (k : ℚ)

@[simp] theorem intValQ_top : intValQ ⊤ = ⊤ := rfl

@[simp] theorem intValQ_coe (m : ℤ) : intValQ (m : WithTop ℤ) = ((m : ℚ) : WithTop ℚ) := rfl

@[simp] theorem valE_int (m : ℤ) : valE (intValQ (m : WithTop ℤ)) = ((m : ℝ) : EReal) := by
  rw [intValQ_coe, valE_coe, Rat.cast_intCast]

theorem valE_int_monotone : Monotone (valE ∘ intValQ) := by
  intro a b h
  cases b using WithTop.recTopCoe with
  | top => exact le_top
  | coe b =>
    cases a using WithTop.recTopCoe with
    | top => exact False.elim (WithTop.not_top_le_coe b h)
    | coe a =>
      change valE (intValQ (a : WithTop ℤ)) ≤ valE (intValQ (b : WithTop ℤ))
      rw [valE_int, valE_int, EReal.coe_le_coe_iff]
      exact_mod_cast WithTop.coe_le_coe.mp h

/-- A finite lower read using only the negative part remains a lower read
when the valuation of a zero determinant is sent to infinity. -/
theorem valE_signed_le (v : WithTop ℤ) :
    ((min 0 ((v.untopD 0 : ℤ) : ℝ) : ℝ) : EReal) ≤ valE (intValQ v) := by
  cases v using WithTop.recTopCoe with
  | top => exact le_top
  | coe m =>
    rw [valE_int, WithTop.untopD_coe, EReal.coe_le_coe_iff]
    exact min_le_right _ _

/-- The C02 expression on a specified finite window of prime indices. -/
noncomputable def masterContent (V : ℕ → WithTop ℚ) (W : Finset ℕ) (A : ℚ) (n : ℕ) : EReal :=
  (∑ p ∈ W, valE (V p) * (Real.log p : EReal) +
    (((A : ℝ) * (n : ℝ) ^ 2 * Real.log n : ℝ) : EReal)) / (((n : ℝ) ^ 2 : ℝ) : EReal)

theorem masterContent_zeroCoeff (V : ℕ → WithTop ℚ) (W : Finset ℕ) (n : ℕ) :
    masterContent V W 0 n =
      ∑ p ∈ W, (valE (V p) * (Real.log p : EReal)) / (((n : ℝ) ^ 2 : ℝ) : EReal) := by
  unfold masterContent
  simp only [Rat.cast_zero, zero_mul, EReal.coe_zero, add_zero]
  rw [div_eq_mul_inv, EReal.sum_mul_of_nonneg_of_ne_top]
  · simp only [div_eq_mul_inv]
  · rw [← EReal.coe_inv]
    exact EReal.coe_nonneg.mpr (inv_nonneg.mpr (sq_nonneg _))
  · rw [← EReal.coe_inv]
    exact EReal.coe_ne_top _

noncomputable def masterIntContent (V : ℕ → WithTop ℤ) (W : Finset ℕ) (A : ℚ) (n : ℕ) : EReal :=
  masterContent (intValQ ∘ V) W A n

/-- A real score sum transfers to actual Gauss content once each score is
a lower bound at its prime. -/
theorem masterIntContent_lower_centered (V : ℕ → WithTop ℤ) (s : ℕ → ℝ)
    (W : Finset ℕ) (A : ℚ) (n : ℕ) (h : ∀ p ∈ W, (s p : EReal) ≤ valE (intValQ (V p))) :
    ((((∑ p ∈ W, s p * Real.log p) + (A : ℝ) * (n : ℝ) ^ 2 * Real.log n) /
      (n : ℝ) ^ 2 : ℝ) : EReal) ≤ masterIntContent V W A n := by
  unfold masterIntContent masterContent
  simp only [Function.comp_apply, EReal.coe_div, EReal.coe_add, EReal.coe_finsetSum]
  apply EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (sq_nonneg _))
  refine add_le_add (sum_le_sum fun p hp ↦ ?_) (le_refl _)
  rw [EReal.coe_mul]
  exact mul_le_mul_of_nonneg_right (h p hp) (EReal.coe_nonneg.mpr (Real.log_natCast_nonneg _))

theorem masterIntContent_lower (V : ℕ → WithTop ℤ) (s : ℕ → ℝ) (W : Finset ℕ) (n : ℕ)
    (h : ∀ p ∈ W, (s p : EReal) ≤ valE (intValQ (V p))) :
    (((∑ p ∈ W, s p * Real.log p) / (n : ℝ) ^ 2 : ℝ) : EReal) ≤ masterIntContent V W 0 n := by
  simpa only [Rat.cast_zero, zero_mul, add_zero] using masterIntContent_lower_centered V s W 0 n h

theorem master_liminf_of_eventual_lower (f : ℕ → EReal) (C : ℝ)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ((C - ε : ℝ) : EReal) ≤ f n) :
    (C : EReal) ≤ liminf f atTop := by
  apply le_of_forall_lt
  intro a ha
  obtain ⟨b, hab, hb⟩ := EReal.lt_iff_exists_real_btwn.mp ha
  have hε : 0 < C - b := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb)
  have he := h (C - b) hε
  rw [sub_sub_cancel] at he
  rw [Filter.liminf_eq]
  exact hab.trans_le (le_sSup he)

end CatalanCore.Uniform.Content.Generic.UR

