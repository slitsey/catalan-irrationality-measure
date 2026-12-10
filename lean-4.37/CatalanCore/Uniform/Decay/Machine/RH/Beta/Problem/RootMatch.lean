module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.MassJacobian

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology

theorem sqrt_ofReal_nonneg {a : ℝ} (ha : 0 ≤ a) :
    Complex.sqrt (a : ℂ) = (Real.sqrt a : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha]
  simp [Complex.sqrt, one_div]

theorem sq_ofReal_positive {u : ℝ} (hu : 1 < u) : sq (u : ℂ) = (realRoot u : ℂ) := by
  rw [sq_eq_sqrt, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
    sqrt_ofReal_nonneg (sub_nonneg.mpr hu.le), sqrt_ofReal_nonneg (by linarith : 0 ≤ u + 1),
    ← Complex.ofReal_mul, ← Real.sqrt_mul (sub_nonneg.mpr hu.le)]
  congr 2
  ring

theorem complexRoot_eq_sq_near {x : ℝ} (hx : 1 < x) :
    complexRoot =ᶠ[𝓝 (x : ℂ)] sq := by
  have he : complexRoot (x : ℂ) = sq (x : ℂ) := by
    rw [complexRoot_ofReal hx, sq_ofReal_positive hx]
  have hn : complexRoot (x : ℂ) + sq (x : ℂ) ≠ 0 := by
    rw [he, ← two_mul, sq_ofReal_positive hx]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast (realRoot_pos hx).ne')
  have hev := ((analyticAt_complexRoot hx).continuousAt.add
    (analyticAt_sq_positive hx).continuousAt).eventually_ne hn
  filter_upwards [hev] with z hz
  have hp : (complexRoot z - sq z) * (complexRoot z + sq z) = 0 := by
    linear_combination complexRoot_squared z - sq_squared z
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hz)

#print axioms complexRoot_eq_sq_near

end CatalanCore.Uniform.Decay.Machine.RH.Beta
