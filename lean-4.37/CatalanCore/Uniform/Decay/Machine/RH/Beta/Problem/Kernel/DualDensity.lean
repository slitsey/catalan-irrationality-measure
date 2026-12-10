module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.AffineLocal
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.FirstMoment

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
open MeasureTheory Matrix Set Filter Topology Bornology

noncomputable def polynomialPairing {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (c : ℕ) : ℂ :=
  ∑ r : Fin p.n, x r * entry p t k r c
noncomputable def dualRow {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (ξ C : ℂ) : ℂ → Fin 4 → ℂ :=
  (fun z => (z-ξ) • polynomialRow t k x z) + C • constantRow p +
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ * polynomialPairing t k x 0) • constantLastRow
noncomputable def dualDensity {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (ξ C : ℂ) (s : ℝ) : ℂ :=
  ((s : ℂ)-ξ) * polynomialColumnDensity t k x s + C * constantDensity p s

theorem dualRow_local {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ) (ξ C : ℂ) :
    IsLocalRow p t k (dualRow t k x ξ C) :=
  (((affine_localRow (polynomialRow_local hp t k x) ξ).add ((constantRow_local hp t k).smul C)).add
    ((constantLast_localRow p t k).smul _))

theorem dualRow_first {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (ξ C z : ℂ) :
    dualRow t k x ξ C z 0 = (z-ξ) * (branchPolynomial x).eval (z₂ z) ∧
    dualRow t k x ξ C z 1 = (z-ξ) * (branchPolynomial x).eval (z₁ z) := by
  simp [dualRow, polynomialRow, constantRow, constantLastRow]

theorem dualRow_third {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (ξ C z : ℂ) :
    dualRow t k x ξ C z 2 = (z-ξ) * polynomialCauchy t k x z + C := by
  simp [dualRow, polynomialRow, constantRow, constantLastRow]

theorem dualRow_fourth {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (ξ C z : ℂ) :
    dualRow t k x ξ C z 3 = (z-ξ) * polynomialLast t k x z + C * constantColumn p z +
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * polynomialPairing t k x 0 := by
  simp [dualRow, polynomialRow, constantRow, constantLastRow]

theorem dualRow_at_base {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (ξ C : ℂ) :
    dualRow t k x ξ C ξ = ![0,0,C,C * constantColumn p ξ +
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * polynomialPairing t k x 0] := by
  funext i
  fin_cases i <;> simp [dualRow, polynomialRow, constantRow, constantLastRow]

theorem source_interval_bound : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖(s : ℂ)‖ ≤ 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2

theorem integrable_dualDensity {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ) (ξ C : ℂ) :
    Integrable (dualDensity t k x ξ C) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hg := integrable_polynomialColumnDensity hp t k x
  have hs := integrable_mul_bounded_source Complex.continuous_ofReal.aestronglyMeasurable hg source_interval_bound
  have hh := (hs.sub (hg.const_mul ξ)).add ((integrable_constantDensity p).const_mul C)
  have hf : (fun s : ℝ => (polynomialColumnDensity t k x s * (s : ℂ) - ξ * polynomialColumnDensity t k x s) + C * constantDensity p s) =
      dualDensity t k x ξ C := by
    funext s
    unfold dualDensity
    ring
  change Integrable (fun s : ℝ => (polynomialColumnDensity t k x s * (s : ℂ) - ξ * polynomialColumnDensity t k x s) + C * constantDensity p s) _ at hh
  rw [hf] at hh
  exact hh

theorem dualDensity_moment {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ) (ξ C : ℂ) (c : ℕ) :
    (∫ s in Icc (0 : ℝ) 1, dualDensity t k x ξ C s * (s : ℂ)^c) =
      polynomialPairing t k x (c+1) - ξ * polynomialPairing t k x c + C * constantMoment p c := by
  have hg := integrable_polynomialColumnDensity hp t k x
  have hI (j : ℕ) := integrable_mul_pow_bounded_source Complex.continuous_ofReal.aestronglyMeasurable hg source_interval_bound j
  have hC := integrable_mul_pow_bounded_source Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_constantDensity p) source_interval_bound c
  have hf : (fun s : ℝ => dualDensity t k x ξ C s * (s : ℂ)^c) =
      (fun s : ℝ => (polynomialColumnDensity t k x s * (s : ℂ)^(c+1) - ξ*(polynomialColumnDensity t k x s * (s : ℂ)^c)) + C*(constantDensity p s * (s : ℂ)^c)) := by
    funext s
    simp only [dualDensity, pow_succ]
    ring
  have hSub : Integrable (fun s : ℝ => polynomialColumnDensity t k x s * (s : ℂ)^(c+1) - ξ*(polynomialColumnDensity t k x s * (s : ℂ)^c))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    have hh := (hI (c+1)).sub ((hI c).const_mul ξ)
    change Integrable (fun s : ℝ => polynomialColumnDensity t k x s * (s : ℂ)^(c+1) - ξ*(polynomialColumnDensity t k x s * (s : ℂ)^c)) _ at hh
    exact hh
  rw [hf, integral_add hSub (hC.const_mul C),
    integral_sub (hI (c+1)) ((hI c).const_mul ξ), integral_const_mul, integral_const_mul,
    polynomialColumnDensity_moment hp t k x, polynomialColumnDensity_moment hp t k x]
  rfl

theorem dualDensity_cauchy {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ) (ξ C : ℂ)
    {z : ℂ} (hz : z.im ≠ 0) :
    cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (dualDensity t k x ξ C) z =
      (2 * Real.pi * Complex.I) * dualRow t k x ξ C z 3 := by
  have hs : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), |z.im| ≤ ‖(s : ℂ)-z‖ := by
    apply ae_of_all
    intro s
    simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using Complex.abs_im_le_norm ((s : ℂ)-z)
  have hg := integrable_polynomialColumnDensity hp t k x
  have hG := integrable_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable hg (abs_pos.mpr hz) hs
  have hC := integrable_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_constantDensity p) (abs_pos.mpr hz) hs
  have hf : (fun s : ℝ => dualDensity t k x ξ C s * ((s : ℂ)-z)⁻¹) =
      (fun s : ℝ => ((z-ξ)*(polynomialColumnDensity t k x s * ((s : ℂ)-z)⁻¹) + polynomialColumnDensity t k x s) + C*(constantDensity p s * ((s : ℂ)-z)⁻¹)) := by
    funext s
    have hn : (s : ℂ)-z ≠ 0 := real_sub_ne_zero hz s
    unfold dualDensity
    field_simp
    <;> ring
  have hi : (∫ s in Icc (0 : ℝ) 1, polynomialColumnDensity t k x s) = polynomialPairing t k x 0 := by
    simpa only [pow_zero,mul_one,polynomialPairing] using polynomialColumnDensity_moment hp t k x 0
  have hAdd : Integrable (fun s : ℝ => (z-ξ)*(polynomialColumnDensity t k x s * ((s : ℂ)-z)⁻¹) + polynomialColumnDensity t k x s)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    have hh := (hG.const_mul (z-ξ)).add hg
    change Integrable (fun s : ℝ => (z-ξ)*(polynomialColumnDensity t k x s * ((s : ℂ)-z)⁻¹) + polynomialColumnDensity t k x s) _ at hh
    exact hh
  unfold cauchyAlong
  rw [hf, integral_add hAdd (hC.const_mul C),
    integral_add (hG.const_mul (z-ξ)) hg, integral_const_mul, integral_const_mul, hi]
  change (z-ξ) * cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (polynomialColumnDensity t k x) z +
    polynomialPairing t k x 0 + C*cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (constantDensity p) z = _
  rw [cauchyAlong_polynomialColumnDensity hp t k x hz, dualRow_fourth]
  unfold constantColumn
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero,Complex.I_ne_zero]
  field_simp
  <;> ring

#print axioms dualDensity_cauchy
#print axioms dualDensity_moment
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel

