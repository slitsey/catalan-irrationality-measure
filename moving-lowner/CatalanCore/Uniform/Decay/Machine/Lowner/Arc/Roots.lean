module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Cubic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

noncomputable def cubeScale (t : ℝ) : ℝ := t ^ (1 / 3 : ℝ)

theorem cubeScale_continuous : Continuous cubeScale :=
  Real.continuous_rpow_const (by norm_num)

theorem cubeScale_zero : cubeScale 0 = 0 := by simp [cubeScale]

theorem cubeScale_pos {t : ℝ} (ht : 0 < t) : 0 < cubeScale t :=
  Real.rpow_pos_of_pos ht _

theorem cubeScale_cube {t : ℝ} (ht : 0 ≤ t) : cubeScale t ^ 3 = t := by
  rw [cubeScale, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

/-- The three distinct directions whose cubes point along the positive imaginary axis. -/
theorem three_cube_directions : ∃ v : Fin 3 → ℂ,
    Function.Injective v ∧ ∀ k, v k ^ 3 = Complex.I := by
  let v : Fin 3 → ℂ := ![-Complex.I,
    ((Real.sqrt 3 : ℂ) + Complex.I) / 2,
    (-(Real.sqrt 3 : ℂ) + Complex.I) / 2]
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hspos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨v, ?_, ?_⟩
  · intro j k hjk
    have hre := congrArg Complex.re hjk
    have him := congrArg Complex.im hjk
    fin_cases j <;> fin_cases k
    all_goals try rfl
    all_goals norm_num [v] at hre
    all_goals norm_num [v] at him
    all_goals linarith
  · intro k
    fin_cases k <;> apply Complex.ext <;>
      norm_num [v, pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.div_im, Complex.normSq] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
#print axioms three_cube_directions

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc


