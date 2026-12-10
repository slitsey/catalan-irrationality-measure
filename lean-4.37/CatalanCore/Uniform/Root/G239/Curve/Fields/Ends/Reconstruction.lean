module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.PairLimits

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology

theorem pair_reconstruction (f g : ℂ → ℂ) (e : ℝ) (b : Bool) {z : ℂ} (hz : z ≠ (e : ℂ)) :
    f z = pairAverage f g z + pairCoefficient f g e b z * (z - e) ^ (if b then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) ∧
    g z = pairAverage f g z - pairCoefficient f g e b z * (z - e) ^ (if b then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) := by
  have hs : Complex.sqrt (z - e) ≠ 0 := sqrt_ne_zero (sub_ne_zero.mpr hz)
  have hp : (z - e) ^ (-1 / 2 : ℂ) = (Complex.sqrt (z - e))⁻¹ := by
    rw [show (-1 / 2 : ℂ) = -(2⁻¹ : ℂ) by norm_num, Complex.cpow_neg]
    rfl
  have hq : (z - e) ^ (1 / 2 : ℂ) = Complex.sqrt (z - e) := by
    simp only [Complex.sqrt, one_div]
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, pairAverage, pairCoefficient, hp, hq]
  all_goals constructor <;> field_simp [hs] <;> ring

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
