module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ScaledMatching
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Embedding
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelAnalytic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix
open scoped Matrix.Norms.Operator

noncomputable def modelFrame (p : Beta.Tuple) (sign κ : ℂ) (upper : Bool) (w d q s : ℂ) : Mat :=
  embed02 (scaledMatchingConstant w * Matrix.diagonal
    (![(if upper then κ⁻¹ else κ) * q ^ p.g, sign * (if upper then κ else κ⁻¹) * d] : Fin 2 → ℂ)) *
    Matrix.diagonal (![1, κ * s * q ^ (-p.g), 1, 1] : Fin 4 → ℂ)

noncomputable def modelCore (p : Beta.Tuple) (sign κ : ℂ) (upper : Bool) (w d q s : ℂ) : Mat :=
  !![((if upper then κ⁻¹ else κ) * q ^ p.g) / 2, 0,
      (sign * (if upper then κ else κ⁻¹) * d) / w, 0;
    0, κ * s * q ^ (-p.g), 0, 0;
    w * ((if upper then κ⁻¹ else κ) * q ^ p.g) / 2, 0,
      -(sign * (if upper then κ else κ⁻¹) * d), 0;
    0, 0, 0, 1]

theorem modelFrame_formula (p : Beta.Tuple) (sign κ : ℂ) (upper : Bool) {w : ℂ} (hw : w ≠ 0) (d q s : ℂ) :
    modelFrame p sign κ upper w d q s = modelCore p sign κ upper w d q s := by
  rw [modelFrame, scaledMatchingConstant_formula hw]
  cases upper <;> ext r a
  all_goals fin_cases r <;> fin_cases a <;>
    simp [modelCore, embed02, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.diagonal_apply] <;> ring

theorem modelFrame_unit (p : Beta.Tuple) (sign κ : ℂ) (upper : Bool) {w d q s : ℂ}
    (hsign : sign ≠ 0) (hκ : κ ≠ 0) (hw : w ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0) :
    IsUnit (modelFrame p sign κ upper w d q s) := by
  have hD : IsUnit (Matrix.diagonal
      (![(if upper then κ⁻¹ else κ) * q ^ p.g, sign * (if upper then κ else κ⁻¹) * d] : Fin 2 → ℂ)) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i
    fin_cases i <;> cases upper <;> simp [isUnit_iff_ne_zero, hsign, hκ, hd, zpow_ne_zero _ hq]
  have hS : IsUnit (Matrix.diagonal (![1, κ * s * q ^ (-p.g), 1, 1] : Fin 4 → ℂ)) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i
    fin_cases i <;> simp [isUnit_iff_ne_zero, hκ, hs, zpow_ne_zero _ hq]
  exact (embed02_unit ((scaledMatchingConstant_unit hw).mul hD)).mul hS

theorem modelCore_analyticAt (p : Beta.Tuple) (sign κ : ℂ) (upper : Bool)
    {w d q s : ℂ → ℂ} {x : ℂ} (hw : AnalyticAt ℂ w x) (hd : AnalyticAt ℂ d x)
    (hq : AnalyticAt ℂ q x) (hs : AnalyticAt ℂ s x) (hw0 : w x ≠ 0) (hq0 : q x ≠ 0) :
    AnalyticAt ℂ (fun z => modelCore p sign κ upper (w z) (d z) (q z) (s z)) x := by
  have hpow := hq.fun_zpow hq0 (n := p.g)
  have hneg := hq.fun_zpow hq0 (n := -p.g)
  apply analyticAt_matrix_of_entries
  intro r a
  fin_cases r <;> fin_cases a <;> dsimp [modelCore]
  all_goals try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  all_goals fun_prop (disch := first | exact hw0 | exact hq0)

theorem modelFrame_analyticAt (p : Beta.Tuple) (sign κ : ℂ) (upper : Bool)
    {w d q s : ℂ → ℂ} {x : ℂ} (hw : AnalyticAt ℂ w x) (hd : AnalyticAt ℂ d x)
    (hq : AnalyticAt ℂ q x) (hs : AnalyticAt ℂ s x) (hw0 : w x ≠ 0) (hq0 : q x ≠ 0) :
    AnalyticAt ℂ (fun z => modelFrame p sign κ upper (w z) (d z) (q z) (s z)) x := by
  apply (modelCore_analyticAt p sign κ upper hw hd hq hs hw0 hq0).congr
  filter_upwards [hw.continuousAt.eventually_ne hw0] with z hz
  exact (modelFrame_formula p sign κ upper hz (d z) (q z) (s z)).symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
