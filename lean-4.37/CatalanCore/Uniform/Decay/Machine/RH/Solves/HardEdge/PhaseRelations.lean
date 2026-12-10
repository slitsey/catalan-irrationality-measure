module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.NominalUniform
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Family
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PhaseReflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology CatalanMeasure.Parametric

theorem CurveData.upper_phase_relations {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) {z : ℂ} (hz : z ∈ X.U) (him : 0 < z.im) :
    C.g 0 z = X.regularPhase z + (P.g0 / P.n0 : ℝ) * X.B z + 2 * phaseRoot X.H z ∧
    C.g 2 z = X.regularPhase z - X.A z - 2 * phaseRoot X.H z ∧
    C.g 1 z = X.S₁ z - (P.g0 / P.n0 : ℝ) * X.B z ∧ C.g 3 z = X.S₃ z := by
  have hu := X.upper z hz him
  dsimp [CurveData.regularPhase]
  refine ⟨?_, ?_, ?_, hu.2.2.2.2.2.2.1.symm⟩
  · linear_combination -(1/2 : ℂ) * hu.2.2.2.2.1 - (1/2 : ℂ) * hu.2.2.2.1
  · linear_combination (1/2 : ℂ) * hu.2.2.2.1 - (1/2 : ℂ) * hu.2.2.2.2.1
  · linear_combination -hu.2.2.2.2.2.1

theorem nominal_sign_square (g : ℤ) : ((-1 : ℂ) ^ g) ^ 2 = 1 := by
  rw [pow_two, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, _root_.zpow_mul]
  norm_num

/-- The full Joukowski power separates into the offset, parity, and analytic primitive factors. -/
theorem CurveData.upper_root_power {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} (X : CurveData C D) (j : ℕ) (o : Offset P)
    {z : ℂ} (hz : z ∈ X.U) (him : 0 < z.im) :
    Beta.z₂ z ^ (Beta.tuple P j o).g =
      (-1 : ℂ) ^ (Beta.nominal P j).g *
        Complex.exp ((P.n0*j : ℝ) * ((P.g0 / P.n0 : ℝ) * X.B z)) * Beta.z₂ z ^ (offset P o).g := by
  have hg : (Beta.tuple P j o).g = (Beta.nominal P j).g + (offset P o).g := by
    rw [StepsProof.tuple_add_offset]
    rfl
  rw [hg, zpow_add₀ (Beta.z₂_ne_zero z)]
  have hq : Beta.z₂ z = -Complex.exp (X.B z) := (X.upper z hz him).2.2.2.2.2.2.2
  have hn : (P.n0 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hP.1
  have he : ((Beta.nominal P j).g : ℂ) * X.B z =
      ((P.n0*j : ℝ) : ℂ) * (((P.g0 / P.n0 : ℝ) : ℂ) * X.B z) := by
    simp only [Beta.nominal, Parameters.g]
    push_cast
    field_simp [hn]
  have hp : Beta.z₂ z ^ (Beta.nominal P j).g =
      (-1 : ℂ) ^ (Beta.nominal P j).g * Complex.exp ((P.n0*j : ℝ) * ((P.g0 / P.n0 : ℝ) * X.B z)) := by
    rw [hq, neg_eq_neg_one_mul, _root_.mul_zpow, ← Complex.exp_intCast_mul, he]
  rw [hp]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

