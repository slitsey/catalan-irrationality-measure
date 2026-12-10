module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ScalarNormalization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.WeightNominal

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology CatalanMeasure.Parametric

/-- The three nontrivial diagonal coefficients after the outer exponential is removed. -/
theorem CurveData.upper_normalization_coefficients {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} (X : CurveData C D) :
    ∀ᶠ z in 𝓝 (-1 : ℂ), z ∈ X.U → 0 < z.im → ∀ j : ℕ, ∀ o : Offset P,
    let m : ℂ := (P.n0*j : ℝ)
    let σ : ℂ := (-1 : ℂ) ^ (Beta.nominal P j).g
    let κ := gapPhase C j
    let w := phaseRoot X.H z
    let d := rowCoefficient (offset P o) X.H rootCoefficient z
    let sign := Solves.sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩
    (σ * κ⁻¹ * Complex.exp (m * X.regularPhase z)) * Beta.z₂ z ^ (Beta.tuple P j o).g /
        Complex.exp (m * C.g 0 z) = Complex.exp (-(2 * (m*w))) * (κ⁻¹ * Beta.z₂ z ^ (offset P o).g) ∧
    (σ * κ⁻¹ * Complex.exp (m * X.regularPhase z)) * rowCoefficient (Beta.tuple P j o) X.H rootCoefficient z /
        Complex.exp (m * C.g 2 z) = Complex.exp (2 * (m*w)) * (sign * κ * d) ∧
    (σ * Complex.exp (m * X.S₁ z)) * (Beta.sq z * Beta.z₂ z ^ (-(Beta.tuple P j o).g)) /
        (Complex.exp (m * C.g 1 z) * κ⁻¹) = κ * Beta.sq z * Beta.z₂ z ^ (-(offset P o).g) := by
  filter_upwards [X.nominal_factor_value hP] with z hnom hz him j o
  dsimp only
  let m : ℂ := (P.n0*j : ℝ)
  let b : ℂ := Complex.exp (m * ((P.g0 / P.n0 : ℝ) * X.B z))
  have hp := X.upper_phase_relations hz him
  have h0 : Complex.exp (m * C.g 0 z) =
      Complex.exp (m * X.regularPhase z) * b * Complex.exp (2 * (m * phaseRoot X.H z)) := by
    dsimp [b]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hp.1]
    ring
  have h2 : Complex.exp (m * C.g 2 z) =
      Complex.exp (m * X.regularPhase z) / Complex.exp (m * X.A z) / Complex.exp (2 * (m * phaseRoot X.H z)) := by
    rw [← Complex.exp_sub, ← Complex.exp_sub]
    congr 1
    rw [hp.2.1]
    ring
  have h1 : Complex.exp (m * C.g 1 z) = Complex.exp (m * X.S₁ z) / b := by
    dsimp [b]
    rw [← Complex.exp_sub]
    congr 1
    rw [hp.2.2.1]
    ring
  have hz0 : z ≠ 0 := by intro he; simpa [he] using him
  have hz1 : z ≠ 1 := by intro he; simpa [he] using him
  have hbase : 1 - 1 / z ≠ 0 := by
    intro he
    apply hz1
    field_simp [hz0] at he
    linear_combination he
  have hd := rowCoefficient_tuple P j o X.H rootCoefficient hz0 hbase
  have hh := normalization_coefficients
    ((-1 : ℂ) ^ (Beta.nominal P j).g) (gapPhase C j)
    (Solves.sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩)
    (Beta.z₂ z ^ (offset P o).g) (rowCoefficient (offset P o) X.H rootCoefficient z)
    (Beta.sq z) (nominalFactor P z ^ j) (Complex.exp (m * X.A z)) b
    (Complex.exp (m * X.regularPhase z)) (Complex.exp (2 * (m * phaseRoot X.H z)))
    (Complex.exp (m * X.S₁ z)) (nominal_sign_square _) (Complex.exp_ne_zero _)
    (zpow_ne_zero _ (Beta.z₂_ne_zero z)) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (hnom j o)
  simp only [_root_.zpow_neg]
  rw [X.upper_root_power hP j o hz him, hd, h0, h2, h1]
  simpa only [m, b, nominalFactor, _root_.zpow_neg, Complex.exp_neg, mul_assoc] using hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

