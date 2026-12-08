module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

import CatalanCore.Uniform.Decay.Machine.Lowner.SimpleRoots
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row1.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row3.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row4.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row5.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row6.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row7.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row8.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row9.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row10.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row12.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row13.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row14.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row16.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row17.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row18.Result
import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row19.Result

public section

/-! Irrationality measures from Löwner determinants with moving poles. -/

namespace MovingLowner

private theorem mono {x μ μ' : ℝ} (hμ : μ' ≤ μ)
    (h : ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ, (q : ℝ) ^ (-μ') < |x - (p : ℝ) / q|) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ, (q : ℝ) ^ (-μ) < |x - (p : ℝ) / q| := by
  filter_upwards [h, Filter.eventually_ge_atTop 1] with q hq h1 p
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (neg_le_neg hμ)).trans_lt (hq p)

private theorem zeta_three_re : (riemannZeta 3).re = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) := Real.summable_one_div_nat_pow.2 (by norm_num)
  have e : ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 3 = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast; rfl
  have h3 : (riemannZeta 3) = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    have := h
    rw [e] at this
    simpa using this
  rw [h3, Complex.ofReal_re, hs.tsum_eq_zero_add]
  simp

/-- `ψ'(a/5) - π²/6`. -/
theorem fifths_sub_zeta2 (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(15.607 : ℝ)) <
        |((∑' n : ℕ, 1 / ((n : ℝ) + (a : ℝ) / 5) ^ 2) - Real.pi ^ 2 / 6) - (p : ℝ) / q| := by
  simpa [CatalanCore.hurwitzTail2, CatalanCore.Uniform.Zeta2FirstTale.zeta2] using CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row8.measure a ha hb

/-- `ψ'(a/5) - π²/2`. -/
theorem fifths_sub_pi2_half (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(414.642 : ℝ)) <
        |((∑' n : ℕ, 1 / ((n : ℝ) + (a : ℝ) / 5) ^ 2) - Real.pi ^ 2 / 2) - (p : ℝ) / q| := by
  simpa [CatalanCore.hurwitzTail2] using CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row9.measure a ha hb

/-- `L(2, χ₋₃) ± π²/9`. -/
theorem chi3_pi2_over_9 (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(8.649 : ℝ)) <
        |((∑' k : ℕ, (1 / ((3 * k + 1 : ℕ) : ℝ) ^ 2 - 1 / ((3 * k + 2 : ℕ) : ℝ) ^ 2)) + (ε : ℝ) * Real.pi ^ 2 / 9) - (p : ℝ) / q| := by
  rcases hε with rfl | rfl
  · simpa [CatalanFrames.P6.chi3L2] using CatalanCore.Uniform.Decay.Machine.Lowner.SimpleRoots.row2_third_measure
  · simpa [CatalanFrames.P6.chi3L2, sub_eq_add_neg, neg_div, neg_mul] using CatalanCore.Uniform.Decay.Machine.Lowner.SimpleRoots.row2_twoThirds_measure

/-- `L(2, χ₋₃) ± π²/27`. -/
theorem chi3_pi2_over_27 (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(12.831 : ℝ)) <
        |((∑' k : ℕ, (1 / ((3 * k + 1 : ℕ) : ℝ) ^ 2 - 1 / ((3 * k + 2 : ℕ) : ℝ) ^ 2)) + (ε : ℝ) * Real.pi ^ 2 / 27) - (p : ℝ) / q| := by
  have hp := CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row4.measure (2/3) (by norm_num)
  have hm := CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row4.measure (1/3) (by norm_num)
  simp only [show ¬ ((2 / 3 : ℚ) = 1 / 3) by norm_num, ite_false, ite_true] at hp hm
  rcases hε with rfl | rfl
  · simpa [CatalanFrames.P6.chi3L2] using hp
  · simpa [CatalanFrames.P6.chi3L2, sub_eq_add_neg, neg_div, neg_mul] using hm

/-- `ψ'(a/5) + v π²` for every rational `v`: the plane of `ψ'(a/5)` and `π²`. -/
theorem fifths_plane (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) (v : ℚ) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(669.271 : ℝ)) <
        |((∑' n : ℕ, 1 / ((n : ℝ) + (a : ℝ) / 5) ^ 2) + (v : ℝ) * Real.pi ^ 2) - (p : ℝ) / q| := by
  by_cases h0 : v = -(1 / 6)
  · subst h0
    have h := mono (μ := 669.271) (μ' := 15.607) (by norm_num) (fifths_sub_zeta2 a ha hb)
    simpa [sub_eq_add_neg, neg_div, div_eq_inv_mul] using h
  by_cases h1 : v = -(1 / 2)
  · subst h1
    have h := mono (μ := 669.271) (μ' := 414.642) (by norm_num) (fifths_sub_pi2_half a ha hb)
    simpa [sub_eq_add_neg, neg_div, div_eq_inv_mul] using h
  have h := CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row10.measure a ha hb (3 * v + 1 / 2) (fun h => h0 (by linarith)) (fun h => h1 (by linarith))
  have e : ((3 * v + 1 / 2 : ℚ) : ℝ) / 3 - 1 / 6 = (v : ℝ) := by push_cast; ring
  simp only [e] at h
  simpa [CatalanCore.hurwitzTail2] using h

/-- `4 ψ'(a/5) - π²`. -/
theorem four_fifths_sub_pi2 (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(87.443 : ℝ)) <
        |(4 * (∑' n : ℕ, 1 / ((n : ℝ) + (a : ℝ) / 5) ^ 2) - Real.pi ^ 2) - (p : ℝ) / q| := by
  simpa [CatalanCore.hurwitzTail2] using CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12.measure a ha hb

/-- `3 ψ'(a/5) - 7π²/6`. -/
theorem three_fifths_sub_pi2 (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(89.342 : ℝ)) <
        |(3 * (∑' n : ℕ, 1 / ((n : ℝ) + (a : ℝ) / 5) ^ 2) - 7 * Real.pi ^ 2 / 6) - (p : ℝ) / q| := by
  simpa [CatalanCore.hurwitzTail2] using CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13.measure a ha hb

/-- `L(2, χ₋₃) + v π²` for every rational `v`: the plane of `L(2, χ₋₃)` and `π²`. -/
theorem chi3_plane (v : ℚ) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(16.720 : ℝ)) <
        |((∑' k : ℕ, (1 / ((3 * k + 1 : ℕ) : ℝ) ^ 2 - 1 / ((3 * k + 2 : ℕ) : ℝ) ^ 2)) + (v : ℝ) * Real.pi ^ 2) - (p : ℝ) / q| := by
  by_cases h0 : v = 1 / 9
  · subst h0
    have h := mono (μ := 16.720) (μ' := 8.649) (by norm_num) (chi3_pi2_over_9 1 (Or.inl rfl))
    simpa [div_eq_inv_mul] using h
  by_cases h1 : v = 1 / 27
  · subst h1
    have h := mono (μ := 16.720) (μ' := 12.831) (by norm_num) (chi3_pi2_over_27 1 (Or.inl rfl))
    simpa [div_eq_inv_mul] using h
  have h := CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row6.measure (1 / 3) (Or.inl rfl) (27 * v / 2 - 3 / 2)
    (fun h => h0 (by linarith)) (fun h => h1 (by linarith))
  have e : (1 / 9 + 2 * ((27 * v / 2 - 3 / 2 : ℚ) : ℝ) / 27) = (v : ℝ) := by push_cast; ring
  simp only [ite_true, e] at h
  exact h

/-- `L(2, χ₋₃)`. -/
theorem chi3 :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(12.839 : ℝ)) <
        |((∑' k : ℕ, (1 / ((3 * k + 1 : ℕ) : ℝ) ^ 2 - 1 / ((3 * k + 2 : ℕ) : ℝ) ^ 2))) - (p : ℝ) / q| := by
  exact CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row1.measure

/-- `L(2, χ₋₃) ± 2π²/27`. -/
theorem chi3_two_pi2_over_27 (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(12.047 : ℝ)) <
        |((∑' k : ℕ, (1 / ((3 * k + 1 : ℕ) : ℝ) ^ 2 - 1 / ((3 * k + 2 : ℕ) : ℝ) ^ 2)) + (ε : ℝ) * (2 * Real.pi ^ 2) / 27) - (p : ℝ) / q| := by
  have hp := CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row5.measure (1/3) (by norm_num)
  have hm := CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row5.measure (2/3) (by norm_num)
  simp only [show ¬ ((2 / 3 : ℚ) = 1 / 3) by norm_num, ite_false, ite_true] at hp hm
  rcases hε with rfl | rfl
  · simpa [CatalanFrames.P6.chi3L2] using hp
  · simpa [CatalanFrames.P6.chi3L2, sub_eq_add_neg, neg_div, neg_mul] using hm

/-- `L(2, χ₋₃) ± π²/18`. -/
theorem chi3_pi2_over_18 (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(15.507 : ℝ)) <
        |((∑' k : ℕ, (1 / ((3 * k + 1 : ℕ) : ℝ) ^ 2 - 1 / ((3 * k + 2 : ℕ) : ℝ) ^ 2)) + (ε : ℝ) * Real.pi ^ 2 / 18) - (p : ℝ) / q| := by
  have hp := CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row3.measure (1/3) (by norm_num)
  have hm := CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row3.measure (2/3) (by norm_num)
  simp only [show ¬ ((2 / 3 : ℚ) = 1 / 3) by norm_num, ite_false, ite_true] at hp hm
  rcases hε with rfl | rfl
  · simpa [CatalanFrames.P6.chi3L2] using hp
  · simpa [CatalanFrames.P6.chi3L2, sub_eq_add_neg, neg_div, neg_mul] using hm

/-- `ψ'(1/6)`. -/
theorem sixth_one :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(16.614 : ℝ)) <
        |((∑' n : ℕ, 1 / ((n : ℝ) + 1 / 6) ^ 2)) - (p : ℝ) / q| := by
  simpa [CatalanCore.hurwitzTail2] using CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row7.third_measure

/-- `ψ'(5/6)`. -/
theorem sixth_five :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(16.614 : ℝ)) <
        |((∑' n : ℕ, 1 / ((n : ℝ) + 5 / 6) ^ 2)) - (p : ℝ) / q| := by
  simpa [CatalanCore.hurwitzTail2] using CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row7.twoThirds_measure

/-- `24 G ± 13π²/6`. -/
theorem catalan_13_pi2 (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(247.841 : ℝ)) <
        |(24 * (∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) + (ε : ℝ) * (13 * Real.pi ^ 2) / 6) - (p : ℝ) / q| := by
  have hp := CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row14.measure (1/4) (by norm_num)
  have hm := CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row14.measure (3/4) (by norm_num)
  simp only [show ¬ ((3 / 4 : ℚ) = 1 / 4) by norm_num, ite_false, ite_true] at hp hm
  rcases hε with rfl | rfl
  · simpa [CatalanLambda.Decay.catalanG] using hp
  · simpa [CatalanLambda.Decay.catalanG, sub_eq_add_neg, neg_div, neg_mul] using hm

/-- `G ± 5π²/48`. -/
theorem catalan_5_pi2 (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(18.856 : ℝ)) <
        |((∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) + (ε : ℝ) * (5 * Real.pi ^ 2) / 48) - (p : ℝ) / q| := by
  rcases hε with rfl | rfl
  · simpa [CatalanLambda.Decay.catalanG] using CatalanCore.Uniform.Decay.Machine.Lowner.SimpleRoots.row15_quarter_measure
  · simpa [CatalanLambda.Decay.catalanG, sub_eq_add_neg, neg_div, neg_mul] using CatalanCore.Uniform.Decay.Machine.Lowner.SimpleRoots.row15_threeQuarters_measure

/-- `ψ'(a/7) - π²/6`. -/
theorem sevenths_sub_zeta2 (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 6) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(43.937 : ℝ)) <
        |((∑' n : ℕ, 1 / ((n : ℝ) + (a : ℝ) / 7) ^ 2) - Real.pi ^ 2 / 6) - (p : ℝ) / q| := by
  simpa [CatalanCore.hurwitzTail2, CatalanCore.Uniform.Zeta2FirstTale.zeta2] using CatalanCore.Uniform.Decay.Machine.Lowner.SimpleRoots.row11_measure a ha hb

/-- `π²/6`, so also `π²`. -/
theorem zeta_two :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(5.895 : ℝ)) <
        |(Real.pi ^ 2 / 6) - (p : ℝ) / q| := by
  exact CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row16.measure

/-- `ζ(3)`. -/
theorem zeta_three :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(5.654 : ℝ)) <
        |((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3)) - (p : ℝ) / q| := by
  rw [← zeta_three_re]
  exact CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row17.measure

/-- The plane of `ζ(3)` and `π²`. -/
theorem zeta_three_pi2_plane (u v : ℚ) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(149.965 : ℝ)) <
        |((u : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) + (v : ℝ) * Real.pi ^ 2) - (p : ℝ) / q| := by
  rw [← zeta_three_re]
  exact CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row18.measure u v huv

/-- The plane of `ζ(3)` and `π⁴`. -/
theorem zeta_three_pi4_plane (u v : ℚ) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(53.661 : ℝ)) <
        |((u : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) + (v : ℝ) * Real.pi ^ 4) - (p : ℝ) / q| := by
  rw [← zeta_three_re]
  exact CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row19.measure u v huv

#print axioms fifths_plane
#print axioms fifths_sub_zeta2
#print axioms fifths_sub_pi2_half
#print axioms four_fifths_sub_pi2
#print axioms three_fifths_sub_pi2
#print axioms chi3_plane
#print axioms chi3
#print axioms chi3_pi2_over_9
#print axioms chi3_two_pi2_over_27
#print axioms chi3_pi2_over_27
#print axioms chi3_pi2_over_18
#print axioms sixth_one
#print axioms sixth_five
#print axioms catalan_13_pi2
#print axioms catalan_5_pi2
#print axioms sevenths_sub_zeta2
#print axioms zeta_two
#print axioms zeta_three
#print axioms zeta_three_pi2_plane
#print axioms zeta_three_pi4_plane

end MovingLowner
