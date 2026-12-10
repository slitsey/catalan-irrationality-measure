module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.FirstColumns
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Transforms

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

noncomputable def complexTt (z : ℂ) : ℂ := 2 * z / (1 + z ^ 2)

noncomputable def analyticMass (p : Tuple) (e : ℤ) (w : ℂ) (z : ℂ) : ℂ :=
  w * z ^ e * (1 - complexTt z) ^ p.h.toNat * complexTt z ^ (p.C.toNat - 2) *
    (4 * z / (1 + z ^ 2) ^ 2)

theorem complexTt_ofReal (z : ℝ) : complexTt (z : ℂ) = (tt z : ℂ) := by
  simp [complexTt, tt]

theorem analyticAt_complexTt {z : ℂ} (hz : 1 + z ^ 2 ≠ 0) :
    AnalyticAt ℂ complexTt z := by
  exact (analyticAt_const.mul analyticAt_id).div
    (analyticAt_const.add (analyticAt_id.pow 2)) hz

theorem analyticAt_analyticMass {p : Tuple} {e : ℤ} {w z : ℂ}
    (hz : z ≠ 0) (hz' : 1 + z ^ 2 ≠ 0) : AnalyticAt ℂ (analyticMass p e w) z := by
  have ht := analyticAt_complexTt hz'
  exact (((analyticAt_const.mul (analyticAt_id.zpow hz)).mul
    ((analyticAt_const.sub ht).pow p.h.toNat)).mul (ht.pow (p.C.toNat - 2))).mul
    ((analyticAt_const.mul analyticAt_id).div
      ((analyticAt_const.add (analyticAt_id.pow 2)).pow 2) (pow_ne_zero 2 hz'))

theorem analyticMass_ofReal_positive (p : Tuple) (e : ℤ) (w : ℂ) {z : ℝ} (hz : 0 ≤ z) :
    analyticMass p e w (z : ℂ) = w * (rowDensity e p.C.toNat p.h.toNat z : ℂ) := by
  simp [analyticMass, rowDensity, complexTt_ofReal, abs_of_nonneg hz]
  ring

theorem analyticMass_ofReal_negative (p : Tuple) (e : ℤ) (w : ℂ) {z : ℝ} (hz : z ≤ 0) :
    analyticMass p e w (z : ℂ) = -w * (rowDensity e p.C.toNat p.h.toNat z : ℂ) := by
  simp [analyticMass, rowDensity, complexTt_ofReal, abs_of_nonpos hz]
  ring

#print axioms analyticAt_analyticMass

end CatalanCore.Uniform.Decay.Machine.RH.Beta
