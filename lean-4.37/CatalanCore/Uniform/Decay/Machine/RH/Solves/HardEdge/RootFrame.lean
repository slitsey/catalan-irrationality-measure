module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RawFrame
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelAnalytic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Matrix Filter Topology
open scoped Matrix.Norms.Operator

noncomputable def rootFrame (p : Beta.Tuple) (m w d : ℂ) (E : Mat) (q s : ℂ) : Mat :=
  E * embed02 (scaledEdge m w * Matrix.diagonal (![q ^ p.g, d] : Fin 2 → ℂ)) *
    Matrix.diagonal (![1, s * q ^ (-p.g), 1, 1] : Fin 4 → ℂ) * decoupleInverse (q ^ (2 * p.g))

theorem rawFrame_eq_rootFrame (p : Beta.Tuple) (m w d : ℂ) (E : Mat) (z : ℂ) :
    rawFrame p m w d E z = rootFrame p m w d E (Beta.z₂ z) (Beta.sq z) := by
  congr 3

noncomputable def rootCore (p : Beta.Tuple) (m w d q s : ℂ) : Mat :=
  !![cosh (2 * (m * w)) * q ^ p.g / 2,
      cosh (2 * (m * w)) * q ^ p.g * (2 * q ^ (2 * p.g))⁻¹,
      exp (-(2 * (m * w))) / w * d, 0;
    -(s * q ^ (-p.g) * q ^ (2 * p.g)), s * q ^ (-p.g), 0, 0;
    w * sinh (2 * (m * w)) * q ^ p.g / 2,
      w * sinh (2 * (m * w)) * q ^ p.g * (2 * q ^ (2 * p.g))⁻¹,
      -exp (-(2 * (m * w))) * d, 0;
    0, 0, 0, 1]

theorem rootFrame_eq_core (p : Beta.Tuple) {m w : ℂ} (d : ℂ) (E : Mat) (q s : ℂ)
    (hm : m ≠ 0) (hw : w ≠ 0) : rootFrame p m w d E q s = E * rootCore p m w d q s := by
  have he : embed02 (scaledEdge m w * Matrix.diagonal (![q ^ p.g, d] : Fin 2 → ℂ)) *
      Matrix.diagonal (![1, s * q ^ (-p.g), 1, 1] : Fin 4 → ℂ) * decoupleInverse (q ^ (2 * p.g)) =
      rootCore p m w d q s := by
    rw [scaledEdge_formula hm hw]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rootCore, embed02, decoupleInverse, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_succ, Matrix.diagonal_apply] <;> ring
  simpa only [rootFrame, Matrix.mul_assoc] using congrArg (fun A : Mat => E * A) he

/-- Replacing the two physical roots by analytic germs gives an analytic frame germ. -/
theorem rootCore_analyticAt (p : Beta.Tuple) (m : ℂ) {w d q s : ℂ → ℂ} {x : ℂ}
    (hw : AnalyticAt ℂ w x) (hd : AnalyticAt ℂ d x)
    (hq : AnalyticAt ℂ q x) (hs : AnalyticAt ℂ s x) (hw0 : w x ≠ 0) (hq0 : q x ≠ 0) :
    AnalyticAt ℂ (fun z => rootCore p m (w z) (d z) (q z) (s z)) x := by
  have hpow := hq.fun_zpow hq0 (n := p.g)
  have hneg := hq.fun_zpow hq0 (n := -p.g)
  have hdouble := hq.fun_zpow hq0 (n := 2 * p.g)
  have hdouble0 : q x ^ (2 * p.g) ≠ 0 := zpow_ne_zero _ hq0
  apply analyticAt_matrix_of_entries
  intro r a
  fin_cases r <;> fin_cases a <;> dsimp [rootCore]
  all_goals try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  all_goals fun_prop (disch := first | exact hw0 | exact hq0 | exact hdouble0 | exact mul_ne_zero (by norm_num) hdouble0)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


