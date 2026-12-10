module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawNorms
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Bounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Geometry
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set CatalanMeasure.Parametric

noncomputable def uncoupling {P : Parameters} (C : Curve P) (j : ℕ) (o : Offset P) (z : ℂ) : ℂ :=
  (2 * Beta.z₂ z ^ (2 * (Beta.tuple P j o).g))⁻¹ *
    Complex.exp ((P.n0*j : ℝ) * (C.g 0 z - C.g 1 z)) * gapPhase C j

/-- The uncoupling remainder has the opposite first-lens exponent. -/
theorem uncoupling_norm {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) (o : Offset P) (z : ℂ) :
    ‖uncoupling C j o z‖ =
      (‖Beta.z₂ z ^ (-(2 * (offset P o).g))‖ / 2) * Real.exp (-(P.n0*j : ℝ) * C.lensPhase z) := by
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hP.1
  have he (a b : ℝ) : (2 * Real.exp a)⁻¹ * Real.exp b = Real.exp (b - a) / 2 := by
    rw [Real.exp_sub]
    field_simp
  rw [uncoupling, norm_mul, norm_mul, norm_inv, norm_mul, norm_ofNat, gapPhase_norm, mul_one,
    Complex.norm_exp, Seams.norm_zpow_exp (Beta.z₂_ne_zero z), Seams.norm_zpow_exp (Beta.z₂_ne_zero z), he,
    div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  rw [StepsProof.tuple_add_offset]
  simp only [StepsProof.addTuple, Beta.nominal, Parameters.g, offset, Curve.lensPhase,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, mul_zero, sub_zero]
  push_cast
  field_simp [hn]
  ring

/-- A positive first-lens margin gives uniform exponential decay of the uncoupling term. -/
theorem uncoupling_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ {z : ℂ | 0 ≤ z.im})
    {c : ℝ} (hc : 0 < c) (hphase : ∀ z ∈ K, c ≤ C.lensPhase z) :
    ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ o : Offset P, ∀ z ∈ K,
      ‖uncoupling C j o z‖ ≤ A * Real.exp (-(P.n0*c)*j) := by
  obtain ⟨A, hA, hb⟩ := Seams.finite_bound hK
    (fun o : Offset P => fun z => Beta.z₂ z ^ (-(2 * (offset P o).g)))
    (fun o => (continuousOn_z₂_upper.mono hKU).zpow₀ _ (fun z _ => Or.inl (Beta.z₂_ne_zero z)))
  refine ⟨A / 2, by positivity, ?_⟩
  intro j o z hz
  rw [uncoupling_norm hP C]
  apply mul_le_mul (div_le_div_of_nonneg_right (hb o z hz) (by norm_num)) _ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left (hphase z hz) (show (0 : ℝ) ≤ P.n0*j by positivity)
  nlinarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


