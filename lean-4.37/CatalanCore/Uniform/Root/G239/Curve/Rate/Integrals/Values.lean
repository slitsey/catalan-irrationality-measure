module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Heights

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanMeasure.Parametric

/-- The two height branches differ by the lens phase. -/
theorem height_difference {P : Parameters} (C : Curve P) (z : ℂ) :
    height₁ C z-height₀ C z=(P.n0 : ℝ)*C.lensPhase z := by
  simp only [height₀,height₁,Curve.lensPhase,Complex.sub_re]
  ring

/-- Move multiplicities give the rate without expanding the move list. -/
theorem rate_from_values {P : Parameters} (C : Curve P) :
    C.rate = -(P.n0 * (
      (P.n0-P.g0 : ℕ)*(C.l 3-C.l 0+Real.log 2) +
      P.g0*(C.l 3-C.l 1) +
      (P.n0+P.b0+P.q0+P.g0+P.h0 : ℕ)*((C.g 2 0).re-C.l 2) +
      (P.n0+P.q0+P.g0+P.h0 : ℕ)*((C.g 3 0).re-C.l 3) +
      (P.q0+P.h0 : ℕ)*(C.l 3-(C.g 3 1).re) +
      P.h0*(C.l 2-(C.g 2 1).re))) / 2 := by
  simp [Curve.rate,Beta.word,Curve.exponent,nsmul_eq_mul]
  left
  ring

#print axioms height_difference
#print axioms rate_from_values
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop

