module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelFrame
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.BandCore

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Matrix

set_option maxHeartbeats 800000 in
theorem modelFrame_band (p : Beta.Tuple) {sign κ w d q : ℂ}
    (hsign : sign ≠ 0) (hκ : κ ≠ 0) (hw : w ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0) (s : ℂ) :
    modelFrame p sign κ true w d q s =
      modelFrame p sign κ false (-w) d q s * Seams.rowSwap (2 * sign * d / (w * q ^ p.g)) := by
  rw [modelFrame_formula p sign κ true hw, modelFrame_formula p sign κ false (neg_ne_zero.mpr hw)]
  have hpow := zpow_ne_zero p.g hq
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [modelCore, Seams.rowSwap, Matrix.mul_apply, Fin.sum_univ_succ, div_eq_mul_inv,
      _root_.mul_inv_rev] <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
theorem modelFrame_gap (p : Beta.Tuple) (sign : ℂ) {κ w q : ℂ}
    (hκ : κ ≠ 0) (hw : w ≠ 0) (hq : q ≠ 0) (d s : ℂ) :
    modelFrame p sign κ true w d q s =
      modelFrame p sign κ false w d q⁻¹ (-s) *
        Matrix.diagonal (![κ⁻¹ ^ 2 * q ^ (2 * p.g), -q ^ (-(2 * p.g)), κ ^ 2, 1] : Fin 4 → ℂ) := by
  rw [modelFrame_formula p sign κ true hw, modelFrame_formula p sign κ false hw]
  have hpow := zpow_ne_zero p.g hq
  have htwice : q ^ (2 * p.g) = (q ^ p.g) ^ 2 := by
    rw [mul_comm (2 : ℤ), _root_.zpow_mul, zpow_ofNat]
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [modelCore, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply,
      _root_.inv_zpow, _root_.zpow_neg, htwice, div_eq_mul_inv] <;> field_simp <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
