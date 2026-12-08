module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Certificate
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.CellSound

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux

 theorem realDev_midpoint {n : ℕ} (p : List (Term n)) (lo hi : Fin n → ℚ) (T W r : ℚ) :
    realDev p ((fun k => (midpoint lo hi k : ℝ)), (fun k => (halfwidth lo hi k : ℝ))) T W r =
      (dev p lo hi T 0 W r : ℝ) := by
  rw [dev_cast]
  simp only [realDev, Rat.cast_zero, add_zero]

 theorem check_of_strict {n : ℕ} {A : CurveIntegral n} {M : ℕ} {ρ R : ℚ} {c : Gaussian}
    {lo hi : Fin n → ℚ} (hM : 0 < M) (hρ : 0 < ρ) (hR : 0 < R)
    (hbox : ∀ k, lo k ≤ hi k) (hρR : ρ ≤ R) (hcR : sq (sub c A.y₀) ≤ (R - ρ) ^ 2)
    (h : StrictCertificate A M ρ R c
      ((fun k => (midpoint lo hi k : ℝ)), (fun k => (halfwidth lo hi k : ℝ)))) :
    check A lo hi M ρ R c = true := by
  let S := eval (derivY A.P) (midpoint lo hi) (1 / 2) c
  let q := inv S
  have heval (p : List (Term n)) (w : Gaussian) :
      toC (eval p (midpoint lo hi) (1 / 2) w) =
        polyVal p (fun k => (midpoint lo hi k : ℝ)) (1 / 2) (toC w) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using eval_toC p (midpoint lo hi) (1 / 2) w
  have hS : toC S = polyVal (derivY A.P) (fun k => (midpoint lo hi k : ℝ)) (1 / 2) (toC c) := heval _ _
  have hq : toC q = (polyVal (derivY A.P) (fun k => (midpoint lo hi k : ℝ)) (1 / 2) (toC c))⁻¹ := by
    rw [show q = inv S from rfl, toC_inv, hS]
  have hdSlope := realDev_midpoint (derivY A.P) lo hi 1 (abs1 c) (5 * ρ)
  have hdRes := realDev_midpoint A.P lo hi 1 (abs1 c) 0
  norm_num only [Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zero] at hdSlope hdRes
  have hslope := h.slope
  rw [← hq, norm1C_toC, hdSlope] at hslope
  have hres := h.residual
  rw [← hq, norm1C_toC, ← heval A.P c, norm1C_toC, hdRes] at hres
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hM, hρ, hR, hbox, ?_, ?_, ?_, hρR, hcR⟩, ?_⟩
  · have hne : toC S ≠ 0 := by rw [hS]; exact h.derivative
    have hone : toC (1, 0) = 1 := by apply Complex.ext <;> simp [toC]
    have hz : toC (sub (1, 0) (mul q S)) = 0 := by
      rw [toC_sub, toC_mul, show q = inv S from rfl, toC_inv, hone, inv_mul_cancel₀ hne, sub_self]
    have he := congrArg norm1C hz
    rw [norm1C_toC] at he
    simp only [norm1C, Complex.zero_re, Complex.zero_im, abs_zero, zero_add] at he
    have hzq : abs1 (sub (1, 0) (mul q S)) = 0 := by exact_mod_cast he
    change abs1 (sub (1, 0) (mul q S)) ≤ 1 / 16
    rw [hzq]
    norm_num
  · change abs1 q * dev (derivY A.P) lo hi 1 0 (abs1 c) (5 * ρ) ≤ 1 / 16
    apply (Rat.cast_le (K := ℝ)).mp
    norm_num only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact hslope.le
  · change (8 / 7 : ℚ) * abs1 q * (abs1 (eval A.P (midpoint lo hi) (1 / 2) c) + dev A.P lo hi 1 0 (abs1 c) 0) ≤ ρ
    apply (Rat.cast_le (K := ℝ)).mp
    norm_num only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]
    exact hres.le
  · apply List.all_eq_true.mpr
    intro i hiNode
    apply List.all_eq_true.mpr
    intro j hjNode
    have hc := h.cells ⟨i, List.mem_range.mp hiNode⟩ ⟨j, List.mem_range.mp hjNode⟩
    simp only [cellTest, Bool.or_eq_true, decide_eq_true_eq]
    rcases hc with ho | hi | hz
    · exact Or.inl (Or.inl ho)
    · exact Or.inl (Or.inr hi)
    · apply Or.inr
      apply (Rat.cast_lt (K := ℝ)).mp
      rw [← normMaxC_toC, heval A.P (node A.y₀ M R i j)]
      have hd' := realDev_midpoint A.P lo hi (1 / 2) (abs1 (node A.y₀ M R i j)) (4 * R / M)
      norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_natCast] at hd'
      rwa [← hd']

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
