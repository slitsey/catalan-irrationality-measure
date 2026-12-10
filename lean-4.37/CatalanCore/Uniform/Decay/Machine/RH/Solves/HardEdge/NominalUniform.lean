module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.NominalValue

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology CatalanMeasure.Parametric

theorem size_exponential (P : Parameters) (j : ℕ) (a : ℂ) :
    Complex.exp ((P.n0*j : ℝ) * a) = Complex.exp ((P.n0 : ℂ) * a) ^ j := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- One fixed neighborhood gives the exact nominal phase identity for every size and offset. -/
theorem CurveData.nominal_factor_value {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} (X : CurveData C D) :
    ∀ᶠ z in 𝓝 (-1 : ℂ), ∀ j : ℕ, ∀ o : Offset P,
      nominalFactor P z ^ j * Complex.exp ((P.n0*j : ℝ) * X.A z) =
        sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ *
          (-1 : ℂ) ^ (Beta.nominal P j).g * gapPhase C j ^ 2 := by
  filter_upwards [X.nominal_factor_constant hP] with z hz
  intro j o
  calc
    _ = (nominalFactor P z * Complex.exp ((P.n0 : ℂ) * X.A z)) ^ j := by
      rw [mul_pow, size_exponential]
    _ = (nominalFactor P (-1) * Complex.exp ((P.n0 : ℂ) * X.A (-1))) ^ j := congrArg (fun a : ℂ => a ^ j) hz
    _ = nominalFactor P (-1) ^ j * Complex.exp ((P.n0*j : ℝ) * X.A (-1)) := by
      rw [mul_pow, size_exponential]
    _ = _ := X.nominal_center_value hP j o

#print axioms CurveData.nominal_factor_value

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
