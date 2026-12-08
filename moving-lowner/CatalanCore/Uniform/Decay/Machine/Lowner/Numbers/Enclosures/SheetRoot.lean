module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.Scaled
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsExpressions
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.Sheet
open Complex Set Integrals Numbers.Box SolveAux
inductive Side where
  | real | upper | lower
  deriving DecidableEq
 def Side.component : Side→ℂ→ℝ
  | .real,z => z.re
  | .upper,z => z.im
  | .lower,z => -z.im
 def Side.Allows : Side→ℂ→Prop
  | .real,_ => True
  | .upper,z => 0≤z.im
  | .lower,z => z.im<0
 theorem Side.component_add (s : Side) (z w : ℂ) : s.component (z+w)=s.component z+s.component w := by
  cases s <;> simp [Side.component] <;> ring
 theorem Side.component_le_norm (s : Side) (z : ℂ) : s.component z≤‖z‖ := by
  cases s
  · exact Complex.re_le_norm z
  · exact Complex.im_le_norm z
  · exact (neg_le_abs z.im).trans (Complex.abs_im_le_norm z)
 theorem Side.sqrt_component_nonneg (s : Side) (z : ℂ) (h : s.Allows z) : 0≤s.component (Complex.sqrt z) := by
  rw [Complex.sqrt_eq_real_add_ite]
  cases s
  · by_cases hz : 0≤z.im <;> simpa [Side.component,hz] using Real.sqrt_nonneg ((‖z‖+z.re)/2)
  · have hi : 0≤z.im := h
    simpa [Side.component,hi] using Real.sqrt_nonneg ((‖z‖-z.re)/2)
  · have hi : ¬0≤z.im := not_le.mpr h
    simpa [Side.component,hi] using Real.sqrt_nonneg ((‖z‖-z.re)/2)
 theorem sqrt_disk (side : Side) (z s : ℂ) (r : ℝ) (hr : 0≤r)
    (hs : 0<side.component s) (ha : side.Allows z)
    (he : ‖z-s^2‖≤side.component s*r) : ‖Complex.sqrt z-s‖≤r := by
  have hsum : side.component s≤‖Complex.sqrt z+s‖ := by
    have hh := side.sqrt_component_nonneg z ha
    have hhadd := side.component_add (Complex.sqrt z) s
    exact (by linarith : side.component s≤side.component (Complex.sqrt z+s)).trans (side.component_le_norm _)
  have hp : ‖Complex.sqrt z-s‖*‖Complex.sqrt z+s‖=‖z-s^2‖ := by
    rw [←norm_mul]
    congr 1
    linear_combination (complexSqrt_square z)
  have hmul := mul_le_mul_of_nonneg_left hsum (norm_nonneg (Complex.sqrt z-s))
  rw [hp] at hmul
  nlinarith
#print axioms sqrt_disk
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.Sheet
