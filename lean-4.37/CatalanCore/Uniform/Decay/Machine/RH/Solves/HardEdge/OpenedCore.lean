module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.UpperScalars
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CoreNormalization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CoreMatching
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.LensLocal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Weight

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator Classical

theorem CurveData.gauge_diagonal {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (j : ℕ) (z : ℂ) :
    X.gauge (P.n0*j : ℝ) (leftConstant C j) z = Matrix.diagonal
      (![(-1 : ℂ) ^ (Beta.nominal P j).g * (gapPhase C j)⁻¹ * Complex.exp ((P.n0*j : ℝ) * X.regularPhase z),
        (-1 : ℂ) ^ (Beta.nominal P j).g * Complex.exp ((P.n0*j : ℝ) * X.S₁ z),
        (-1 : ℂ) ^ (Beta.nominal P j).g * (gapPhase C j)⁻¹ * Complex.exp ((P.n0*j : ℝ) * X.regularPhase z),
        Complex.exp ((P.n0*j : ℝ) * X.S₃ z)] : Fin 4 → ℂ) := by
  rw [CurveData.gauge, leftConstant, phaseGauge, Matrix.diagonal_mul_diagonal]
  congr 1
  ext a
  fin_cases a <;> simp [CurveData.regularPhase]

theorem outer_upper_diagonal {P : Parameters} (C : Curve P) (j : ℕ) {z : ℂ} (him : 0 < z.im) :
    outer C j z = Matrix.diagonal
      (![Complex.exp ((P.n0*j : ℝ) * C.g 0 z),
        Complex.exp ((P.n0*j : ℝ) * C.g 1 z) * (gapPhase C j)⁻¹,
        Complex.exp ((P.n0*j : ℝ) * C.g 2 z),
        Complex.exp ((P.n0*j : ℝ) * C.g 3 z)] : Fin 4 → ℂ) := by
  rw [outer]
  congr 1
  ext a
  fin_cases a <;> simp [phase, him.le, Seams.freePhase_eq_gapPhase_inv]

/-- Exact normalization of the opened core, before the exponentially small uncoupling remainder. -/
theorem CurveData.upper_opened_core {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} (X : CurveData C D) :
    ∀ᶠ z in 𝓝 (-1 : ℂ), z ∈ X.U → 0 < z.im → ∀ j : ℕ, ∀ t : ℂ, ∀ o : Offset P,
    let p := Beta.tuple P j o
    let r := if z ∈ D.rowLeft then -(rawRowWeight p t false z)⁻¹ else 0
    X.gauge (P.n0*j : ℝ) (leftConstant C j) z *
      embed02 (scaledEdge (P.n0*j : ℝ) (phaseRoot X.H z) *
        Matrix.diagonal (![Beta.z₂ z ^ p.g, rowCoefficient p X.H rootCoefficient z] : Fin 2 → ℂ)) *
      Matrix.diagonal (![1, Beta.sq z * Beta.z₂ z ^ (-p.g), 1, 1] : Fin 4 → ℂ) *
      (1 + Matrix.single 2 0 r) * (outer C j z)⁻¹ =
    matchingCore (offset P o) (Solves.sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩)
      (gapPhase C j) (decide (z ∈ D.rowLeft)) (P.n0*j : ℝ) (phaseRoot X.H z)
      (rowCoefficient (offset P o) X.H rootCoefficient z) (Beta.z₂ z) (Beta.sq z) := by
  filter_upwards [X.upper_normalization_coefficients hP] with z hcoeff hz him j t o
  dsimp only
  have hz0 : z ≠ 0 := by intro he; simpa [he] using him
  have hz1 : z ≠ 1 := by intro he; simpa [he] using him
  have hw := phaseRoot_ne_zero (X.coefficient_ne z hz) him.ne'
  have hR := rootCoefficient_ne_of_ne_one hz1
  have hs := Beta.sq_ne_zero_offReal him.ne'
  have hd := (rowCoefficient_germ (Beta.tuple P j o) (X.analytic z hz).2.1
    (rootCoefficient_analyticAt_left (X.negative_re z hz)) hz0 hz1 (X.coefficient_ne z hz) hR).2
  have hrel := phaseRoot_factor X.H him.ne'
  rw [if_pos him] at hrel
  have hell := rowCoefficient_matches (Beta.tuple P j o) X.H rootCoefficient (t := t) hw hR hs hrel
  have hrow : rowCoefficient (Beta.tuple P j o) X.H rootCoefficient z *
      (if z ∈ D.rowLeft then -(rawRowWeight (Beta.tuple P j o) t false z)⁻¹ else 0) /
        (Beta.z₂ z ^ (Beta.tuple P j o).g) = if z ∈ D.rowLeft then -(phaseRoot X.H z / 2) else 0 := by
    rw [← hell]
    split_ifs <;> field_simp [zpow_ne_zero _ (Beta.z₂_ne_zero z)] <;> simp
  obtain ⟨hA, hB, hS⟩ := hcoeff hz him j o
  have h3 : Complex.exp ((P.n0*j : ℝ) * X.S₃ z) / Complex.exp ((P.n0*j : ℝ) * C.g 3 z) = 1 := by
    rw [(X.upper z hz him).2.2.2.2.2.2.1]
    exact div_self (Complex.exp_ne_zero _)
  rw [X.gauge_diagonal, outer_upper_diagonal C j him]
  have hcore := core_diagonal_normalization
    (scaledEdge (P.n0*j : ℝ) (phaseRoot X.H z))
    (Beta.z₂ z ^ (Beta.tuple P j o).g) (rowCoefficient (Beta.tuple P j o) X.H rootCoefficient z)
    (Beta.sq z * Beta.z₂ z ^ (-(Beta.tuple P j o).g))
    ((-1 : ℂ) ^ (Beta.nominal P j).g * (gapPhase C j)⁻¹ * Complex.exp ((P.n0*j : ℝ) * X.regularPhase z))
    ((-1 : ℂ) ^ (Beta.nominal P j).g * Complex.exp ((P.n0*j : ℝ) * X.S₁ z))
    (Complex.exp ((P.n0*j : ℝ) * X.S₃ z))
    (Complex.exp ((P.n0*j : ℝ) * C.g 0 z))
    (Complex.exp ((P.n0*j : ℝ) * C.g 1 z) * (gapPhase C j)⁻¹)
    (Complex.exp ((P.n0*j : ℝ) * C.g 2 z)) (Complex.exp ((P.n0*j : ℝ) * C.g 3 z))
    (if z ∈ D.rowLeft then -(phaseRoot X.H z / 2) else 0)
    (Complex.exp (-(2 * (((P.n0*j : ℝ) : ℂ) * phaseRoot X.H z))))
    (Complex.exp (2 * (((P.n0*j : ℝ) : ℂ) * phaseRoot X.H z)))
    ((gapPhase C j)⁻¹ * Beta.z₂ z ^ (offset P o).g)
    (Solves.sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ * gapPhase C j * rowCoefficient (offset P o) X.H rootCoefficient z)
    (gapPhase C j * Beta.sq z * Beta.z₂ z ^ (-(offset P o).g))
    (if z ∈ D.rowLeft then -(rawRowWeight (Beta.tuple P j o) t false z)⁻¹ else 0)
    (zpow_ne_zero _ (Beta.z₂_ne_zero z)) (Complex.exp_ne_zero _)
    (mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero (Complex.exp_ne_zero _)))
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) hA hB hrow hS h3
  rw [hcore]
  dsimp [matchingCore, normalizedScaledBlock, matchingDiagonal]
  congr 2
  by_cases ho : z ∈ D.rowLeft <;> simp [ho]
  all_goals ext r a
  all_goals fin_cases r <;> fin_cases a <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge



