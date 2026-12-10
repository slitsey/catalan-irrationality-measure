module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.UpperScalars
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Weight
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootOrientation

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology CatalanMeasure.Parametric

theorem quotient_of_normalized_coefficients (E a d O₀ O₂ w x y A B : ℂ)
    (hE : E ≠ 0) (ha : a ≠ 0) (hd : d ≠ 0) (hO₀ : O₀ ≠ 0) (hO₂ : O₂ ≠ 0)
    (hw : w ≠ 0) (hA : E*a/O₀ = x*A) (hB : E*d/O₂ = y*B) :
    (O₂/O₀) * (2*d/(w*a))⁻¹ = (w/2) * ((x*A)/(y*B)) := by
  rw [← hA, ← hB]
  field_simp
  <;> ring

/-- The extra opened-row coefficient carries four more decaying edge phases. -/
theorem CurveData.upper_row_ratio {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} (X : CurveData C D) :
    ∀ᶠ z in 𝓝 (-1 : ℂ), z ∈ X.U → 0 < z.im → ∀ j : ℕ, ∀ t : ℂ, ∀ o : Offset P,
    Complex.exp ((P.n0*j : ℝ) * (C.g 2 z - C.g 0 z)) *
      (rawRowWeight (Beta.tuple P j o) t false z)⁻¹ =
      (phaseRoot X.H z * Beta.z₂ z ^ (offset P o).g /
        (2 * Solves.sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ * gapPhase C j ^ 2 *
          rowCoefficient (offset P o) X.H rootCoefficient z)) *
        Complex.exp (-(4 * (((P.n0*j : ℝ) : ℂ) * phaseRoot X.H z))) := by
  filter_upwards [X.upper_normalization_coefficients hP] with z hh hz him j t o
  obtain ⟨hA, hB, hS⟩ := hh hz him j o
  have hz0 : z ≠ 0 := by intro he; simpa [he] using him
  have hz1 : z ≠ 1 := by intro he; simpa [he] using him
  have hR := rootCoefficient_ne_of_ne_one hz1
  have hH := X.coefficient_ne z hz
  have hw := phaseRoot_ne_zero hH him.ne'
  have hd := (rowCoefficient_germ (Beta.tuple P j o) (X.analytic z hz).2.1
    (rootCoefficient_analyticAt_left (X.negative_re z hz)) hz0 hz1 hH hR).2
  have hrel := phaseRoot_factor X.H him.ne'
  rw [if_pos him] at hrel
  have hell := rowCoefficient_matches (Beta.tuple P j o) X.H rootCoefficient (t := t)
    hw hR (Beta.sq_ne_zero_offReal him.ne') hrel
  have hE : (-1 : ℂ) ^ (Beta.nominal P j).g * (gapPhase C j)⁻¹ *
      Complex.exp ((P.n0*j : ℝ) * X.regularPhase z) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (inv_ne_zero (Complex.exp_ne_zero _))) (Complex.exp_ne_zero _)
  have hquot := quotient_of_normalized_coefficients _ _ _ _ _ _ _ _ _ _ hE
    (zpow_ne_zero _ (Beta.z₂_ne_zero z)) hd (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) hw hA hB
  have hexp : Complex.exp ((P.n0*j : ℝ) * (C.g 2 z - C.g 0 z)) =
      Complex.exp ((P.n0*j : ℝ) * C.g 2 z) / Complex.exp ((P.n0*j : ℝ) * C.g 0 z) := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  rw [hexp, ← hell, hquot]
  rw [show -(4 * (((P.n0*j : ℝ) : ℂ) * phaseRoot X.H z)) =
    -(2 * (((P.n0*j : ℝ) : ℂ) * phaseRoot X.H z)) - 2 * (((P.n0*j : ℝ) : ℂ) * phaseRoot X.H z) by ring,
    Complex.exp_sub]
  field_simp
  <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
