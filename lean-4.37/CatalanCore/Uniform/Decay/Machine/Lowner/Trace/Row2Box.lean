module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Data

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2

open CatalanCore.Uniform.Decay.Machine.Lowner.Row2
open Complex

theorem box_coarse (v : Numbers.Values) (hv : Numbers.Box v) :
    -(385 / 1000 : ℝ) ≤ v.xi ∧ v.xi ≤ -(384 / 1000 : ℝ) ∧
      (404 / 1000 : ℝ) ≤ v.eta ∧ v.eta ≤ (405 / 1000 : ℝ) ∧ v.v ≤ -(404 / 1000 : ℝ) := by
  rcases hv with ⟨hs, hvv, hA, hxi, heta⟩
  norm_num [Numbers.xiLo, Numbers.xiHi, Numbers.etaLo, Numbers.etaHi, Numbers.vHi] at hxi heta hvv
  constructor
  · linarith [hxi.1]
  constructor
  · linarith [hxi.2]
  constructor
  · linarith [heta.1]
  constructor
  · linarith [heta.2]
  · linarith [hvv.2]

/-- A coarse rational box separates the two algebraic tip markings. -/
theorem numerator_tip_re_neg (v : Numbers.Values) (hv : Numbers.Box v) :
    (CoverAux.eval (Numbers.numerator v.v) ((v.xi : ℂ) + (v.eta : ℂ) * I)).re < 0 := by
  obtain ⟨hxl, hxu, hel, heu, hvv⟩ := box_coarse v hv
  have hx : v.xi < 0 := by linarith
  have he : 0 < v.eta := by linarith
  have hx2 : v.xi ^ 2 ≤ (385 / 1000 : ℝ) ^ 2 := by nlinarith
  have he2 : v.eta ^ 2 ≤ (405 / 1000 : ℝ) ^ 2 := by nlinarith
  have hxe : v.xi ^ 2 - v.eta ^ 2 ≤ 0 := by nlinarith
  have hk : (0 : ℝ) < Numbers.k := by norm_num [Numbers.k, Numbers.a, Numbers.c, Numbers.g]
  have hb : (0 : ℝ) < Numbers.b := by norm_num [Numbers.b, Numbers.a, Numbers.c, Numbers.g]
  have hd : (0 : ℝ) < Numbers.d := by norm_num [Numbers.d, Numbers.a, Numbers.c, Numbers.g]
  have hp6 : 6 * v.xi ^ 2 * v.eta ^ 2 ≤ 6 * (385 / 1000 : ℝ) ^ 2 * (405 / 1000 : ℝ) ^ 2 := by
    nlinarith [mul_le_mul hx2 he2 (sq_nonneg v.eta) (by positivity : (0 : ℝ) ≤ (385 / 1000) ^ 2)]
  have hp3 : 3 * (Numbers.k : ℝ) * (-v.xi) * v.eta ^ 2 ≤
      3 * (Numbers.k : ℝ) * (385 / 1000) * (405 / 1000) ^ 2 := by
    have hprod := mul_le_mul (show -v.xi ≤ (385 / 1000 : ℝ) by linarith) he2
      (sq_nonneg v.eta) (by norm_num : (0 : ℝ) ≤ 385 / 1000)
    nlinarith
  have hneg1 : (Numbers.k : ℝ) * v.xi ^ 3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le (by nlinarith [sq_nonneg v.xi])
  have hneg2 : (Numbers.b : ℝ) * (v.xi ^ 2 - v.eta ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le hxe
  have hneg3 : (Numbers.d : ℝ) * v.xi ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le hx.le
  have hnumeric : 6 * (385 / 1000 : ℝ) ^ 2 * (405 / 1000) ^ 2 +
      3 * (Numbers.k : ℝ) * (385 / 1000) * (405 / 1000) ^ 2 - 404 / 1000 < 0 := by
    norm_num [Numbers.k, Numbers.a, Numbers.c, Numbers.g]
  have hform : (CoverAux.eval (Numbers.numerator v.v) ((v.xi : ℂ) + (v.eta : ℂ) * I)).re =
      -v.xi ^ 4 + 6 * v.xi ^ 2 * v.eta ^ 2 - v.eta ^ 4 +
      (Numbers.k : ℝ) * (v.xi ^ 3 - 3 * v.xi * v.eta ^ 2) +
      (Numbers.b : ℝ) * (v.xi ^ 2 - v.eta ^ 2) + (Numbers.d : ℝ) * v.xi + v.v := by
    simp [CoverAux.eval, Numbers.numerator, pow_succ, Complex.mul_re, Complex.mul_im]
    ring
  rw [hform]
  nlinarith [sq_nonneg (v.xi ^ 2), sq_nonneg (v.eta ^ 2)]

#print axioms numerator_tip_re_neg

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2

