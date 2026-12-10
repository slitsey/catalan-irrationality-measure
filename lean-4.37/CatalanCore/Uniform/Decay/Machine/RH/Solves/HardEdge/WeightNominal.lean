module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.WeightRatio
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Algebra

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex CatalanMeasure.Parametric

/-- The nominal row coefficient is one fixed analytic factor raised to the size, times its offset coefficient. -/
theorem rowCoefficient_tuple (P : Parameters) (j : ℕ) (o : Offset P) (H R : ℂ → ℂ) {z : ℂ}
    (hz : z ≠ 0) (hbase : 1 - 1 / z ≠ 0) :
    rowCoefficient (Beta.tuple P j o) H R z = rowCoefficient (offset P o) H R z *
      ((1 - 1 / z) ^ (Beta.nominal P 1).h * z ^ (-(Beta.nominal P 1).C)) ^ j := by
  have hh : (Beta.tuple P j o).h = (offset P o).h + (Beta.nominal P j).h := by
    rw [StepsProof.tuple_add_offset]
    dsimp [StepsProof.addTuple, offset]
    omega
  have hc : (Beta.tuple P j o).C = (offset P o).C + (Beta.nominal P j).C := by
    rw [StepsProof.tuple_add_offset]
    dsimp [StepsProof.addTuple, offset]
    omega
  rw [rowCoefficient_split _ _ H R (Beta.nominal P j).h (Beta.nominal P j).C hh hc hz hbase]
  have hnh : (Beta.nominal P j).h = (Beta.nominal P 1).h * (j : ℤ) := by
    simp [Beta.nominal, Parameters.h]
  have hnC : (Beta.nominal P j).C = (Beta.nominal P 1).C * (j : ℤ) := by
    simp [Beta.nominal, Parameters.C, Parameters.L, Parameters.n, Parameters.b, Parameters.q, Parameters.g]
    ring
  simp only [hnh, hnC, ← neg_mul, zpow_mul, zpow_natCast, mul_pow]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
