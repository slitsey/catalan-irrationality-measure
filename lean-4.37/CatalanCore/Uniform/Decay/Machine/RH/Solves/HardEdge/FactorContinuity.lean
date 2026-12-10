module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootContinuity
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ColumnOrders

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Filter Topology Matrix
open scoped Matrix.Norms.Operator

theorem embed02_continuousAt {A : ℂ → Mat2} {e : ℂ} (hA : ContinuousAt A e) :
    ContinuousAt (fun z => embed02 (A z)) e := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [embed02]
  all_goals first | exact continuousAt_const | exact continuousAt_pi.mp (continuousAt_pi.mp hA _) _

theorem decoupleInverse_continuousAt {c : ℂ → ℂ} {e : ℂ}
    (hc : ContinuousAt c e) (hc0 : c e ≠ 0) :
    ContinuousAt (fun z => decoupleInverse (c z)) e := by
  have hi : ContinuousAt (fun z => (2 * c z)⁻¹) e :=
    (continuousAt_const.mul hc).inv₀ (mul_ne_zero (by norm_num) hc0)
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [decoupleInverse]
  all_goals first | exact continuousAt_const | exact hc.neg | exact hi

theorem activeWeight_continuousAt (p : Beta.Tuple) {d : ℂ → ℂ}
    (hd : ContinuousAt d (-1)) : ContinuousAt (fun z => activeWeight p (d z) z) (-1) := by
  have hz := z₂_continuousAt_neg_one.zpow₀ p.g (Or.inl (Solves.z₂_ne_zero (-1)))
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [activeWeight]
  all_goals first | exact continuousAt_const | exact hz | exact hd

theorem spectatorWeight_continuousAt (p : Beta.Tuple) :
    ContinuousAt (spectatorWeight p) (-1) := by
  have hz := z₂_continuousAt_neg_one.zpow₀ (-p.g) (Or.inl (Solves.z₂_ne_zero (-1)))
  have hs := (sq_continuousAt_end (e := (-1 : ℂ)) (by norm_num)).mul hz
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [spectatorWeight, Matrix.diagonal]
  all_goals norm_num
  all_goals first | exact continuousAt_const | simpa only [Pi.mul_def, _root_.zpow_neg] using hs

theorem decouple_continuousAt {c : ℂ → ℂ} {e : ℂ}
    (hc : ContinuousAt c e) (hc0 : c e ≠ 0) :
    ContinuousAt (fun z => decouple (c z)) e := by
  have hi : ContinuousAt (fun z => -((2 * c z)⁻¹)) e :=
    ((continuousAt_const.mul hc).inv₀ (mul_ne_zero (by norm_num) hc0)).neg
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [decouple]
  all_goals first | exact continuousAt_const | exact hc | exact hi
noncomputable def columnOrderFactor (p : Beta.Tuple) (d : ℂ → ℂ) (E : ℂ → Mat) (z : ℂ) : ℝ :=
  512 * ‖E z‖ * ‖embed02 (activeWeight p (d z) z)‖ *
    ‖spectatorWeight p z‖ * ‖decoupleInverse (Beta.z₂ z ^ (2 * p.g))‖

theorem columnOrderFactor_continuousAt (p : Beta.Tuple) {d : ℂ → ℂ} {E : ℂ → Mat}
    (hd : ContinuousAt d (-1)) (hE : ContinuousAt E (-1)) :
    ContinuousAt (columnOrderFactor p d E) (-1) := by
  have hA := (embed02_continuousAt (activeWeight_continuousAt p hd)).norm
  have hS := (spectatorWeight_continuousAt p).norm
  have hR := (decoupleInverse_continuousAt
    (z₂_continuousAt_neg_one.zpow₀ (2 * p.g) (Or.inl (Solves.z₂_ne_zero (-1))))
    (zpow_ne_zero _ (Solves.z₂_ne_zero (-1)))).norm
  exact (((continuousAt_const.mul hE.norm).mul hA).mul hS).mul hR

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


