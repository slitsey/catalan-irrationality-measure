module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Set Complex

/-- Cancellation of the elementary fields is independent of the design. -/
theorem height_derivative_algebra (n b q g h σ : ℝ) (hn : n ≠ 0)
    (z S y y₃ d : ℂ) (hz : z ≠ 0) (hz1 : z-1 ≠ 0) (hS : S ≠ 0) :
    n * (-((y₃+(b/n:ℝ)/z+(q/n:ℝ)/(z-1))*d).re +
      (((y+(-σ*g/n:ℝ)/S-(h/n:ℝ)/(z-1)+((n+b+q+g+h)/n:ℝ)/z)*d).re +
        (σ*g/n)*(d/S).re)) +
      (h+q)*(d/(z-1)).re-(n+q+g+h)*(d/z).re =
        n*((y-y₃)*d).re := by
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have hre (c : ℝ) (v : ℂ) : ((c:ℂ)*v).re = c*v.re := by
    simp [Complex.mul_re]
  calc
    _ = ((n:ℂ)*(-((y₃+(b/n:ℝ)/z+(q/n:ℝ)/(z-1))*d)+
      ((y+(-σ*g/n:ℝ)/S-(h/n:ℝ)/(z-1)+((n+b+q+g+h)/n:ℝ)/z)*d)+
      (σ*g/n:ℝ)*(d/S))+(h+q:ℝ)*(d/(z-1))-(n+q+g+h:ℝ)*(d/z)).re := by
        simp only [Complex.add_re,Complex.sub_re,Complex.neg_re,hre]
        ring
    _ = _ := by
      rw [show n*((y-y₃)*d).re = ((n:ℂ)*((y-y₃)*d)).re by simp]
      congr 1
      push_cast
      field_simp [hnC,hz,hz1,hS]
      ring

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
