module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootFrame

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix Filter Topology
open scoped Matrix.Norms.Operator

theorem rootFrame_unit (p : Beta.Tuple) {m w d q s : ℂ} {E : Mat}
    (hm : m ≠ 0) (hw : w ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0) (hE : IsUnit E) :
    IsUnit (rootFrame p m w d E q s) := by
  have hA : IsUnit (Matrix.diagonal (![q ^ p.g, d] : Fin 2 → ℂ)) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro a
    fin_cases a <;> simp [isUnit_iff_ne_zero, hd, zpow_ne_zero _ hq]
  have hS : IsUnit (Matrix.diagonal (![1, s * q ^ (-p.g), 1, 1] : Fin 4 → ℂ)) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro a
    fin_cases a <;> simp [isUnit_iff_ne_zero, hs, zpow_ne_zero _ hq]
  exact ((hE.mul (embed02_unit ((scaledEdge_unit hm hw).mul hA))).mul hS).mul
    (decoupleInverse_unit (zpow_ne_zero _ hq))

theorem rootFrame_analyticAt (p : Beta.Tuple) {m : ℂ} (hm : m ≠ 0)
    {w d q s : ℂ → ℂ} {E : ℂ → Mat} {x : ℂ}
    (hw : AnalyticAt ℂ w x) (hd : AnalyticAt ℂ d x)
    (hq : AnalyticAt ℂ q x) (hs : AnalyticAt ℂ s x) (hE : AnalyticAt ℂ E x)
    (hw0 : w x ≠ 0) (hq0 : q x ≠ 0) :
    AnalyticAt ℂ (fun z => rootFrame p m (w z) (d z) (E z) (q z) (s z)) x := by
  apply (hE.fun_mul (rootCore_analyticAt p m hw hd hq hs hw0 hq0)).congr
  filter_upwards [hw.continuousAt.eventually_ne hw0] with z hz
  exact (rootFrame_eq_core p (d z) (E z) (q z) (s z) hm hz).symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
