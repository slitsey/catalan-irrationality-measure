module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelGauge

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Matrix
open scoped Matrix.Norms.Operator

noncomputable def baseModelInverse (p : Beta.Tuple) (w d q s : ℂ) : Mat :=
  !![q ^ (-p.g), 0, q ^ (-p.g) / w, 0;
    0, q ^ p.g / s, 0, 0;
    w / (2 * d), 0, -(1 / (2 * d)), 0;
    0, 0, 0, 1]

set_option maxHeartbeats 800000 in
theorem modelFrame_base_inverse (p : Beta.Tuple) {w d q s : ℂ}
    (hw : w ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0) :
    (modelFrame p 1 1 true w d q s)⁻¹ = baseModelInverse p w d q s := by
  apply Matrix.inv_eq_right_inv
  rw [modelFrame_formula p 1 1 true hw]
  have hpow := zpow_ne_zero p.g hq
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [modelCore, baseModelInverse, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, _root_.zpow_neg] <;> field_simp <;> ring

theorem modelFrame_inverse_factor (p : Beta.Tuple) {sign κ w d q s : ℂ}
    (hsign : sign ≠ 0) (hκ : κ ≠ 0) (hw : w ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0)
    (upper : Bool) :
    (modelFrame p sign κ upper w d q s)⁻¹ =
      modelGauge sign⁻¹ κ⁻¹ upper * baseModelInverse p w d q s := by
  rw [modelFrame_factor p sign κ upper hw, Matrix.mul_inv_rev,
    modelGauge_inverse hsign hκ, modelFrame_base_inverse p hw hd hq hs]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
