module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.RootLimit
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Defs

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Polynomial CatalanMeasure.Parametric

noncomputable def minusOnePolynomial {P : Parameters} (d : AlgebraicData P) (z : ℂ) : ℂ[X] :=
  C (z ^ 3 * (z - 1) ^ 3) * X ^ 4 -
  C ((((AlgebraicData.a2 P - AlgebraicData.b2 P : ℝ) : ℂ) * z ^ 3 * (z - 1) ^ 2 * (z + 1)) -
    (((2 * AlgebraicData.a3 P + AlgebraicData.b1 P : ℝ) : ℂ) * z ^ 2 * (z - 1) ^ 3 * (z + 1))) * X ^ 3 +
  C (z * (z - 1) * d.N2 z * (z + 1)) * X ^ 2 -
  C (d.N3 z * (z + 1) ^ 2) * X + C (d.N4 z * (z + 1) ^ 3)

theorem minus_one_rescaling {P : Parameters} (d : AlgebraicData P) (w z : ℂ) :
    (minusOnePolynomial d z).eval ((z+1)*w) = (z+1)^3 * d.G w z := by
  simp only [minusOnePolynomial,AlgebraicData.G,AlgebraicData.GPolynomial,
    eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
  ring

theorem minus_one_coefficient_continuous {P : Parameters} (d : AlgebraicData P) (i : ℕ) :
    Continuous (fun z : ℂ => (minusOnePolynomial d z).coeff i) := by
  simp only [minusOnePolynomial,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
  unfold AlgebraicData.N2 AlgebraicData.N3 AlgebraicData.N4
  split_ifs <;> fun_prop

theorem minus_one_coefficient_four {P : Parameters} (d : AlgebraicData P) (z : ℂ) :
    (minusOnePolynomial d z).coeff 4 = z ^ 3 * (z - 1) ^ 3 := by
  simp only [minusOnePolynomial,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num

theorem minus_one_degree_le {P : Parameters} (d : AlgebraicData P) (z : ℂ) :
    (minusOnePolynomial d z).natDegree ≤ 4 := by
  unfold minusOnePolynomial
  compute_degree

theorem minus_one_zero {P : Parameters} (d : AlgebraicData P) :
    minusOnePolynomial d (-1) = C 8 * X ^ 4 := by
  apply Polynomial.ext
  intro i
  simp only [minusOnePolynomial,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num

theorem minus_one_weighted_limit {P : Parameters} {d : AlgebraicData P} {e : CatalanCore.Uniform.Decay.Machine.RH.Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (k : Fin 4) :
    Tendsto (fun z : ℂ => (z+1)*y k z) (𝓝[{z : ℂ | 0 < z.im}] (-1 : ℂ)) (𝓝 0) := by
  have hlead : (minusOnePolynomial d (-1)).coeff 4 ≠ 0 := by rw [minus_one_coefficient_four]; norm_num
  have hcoeff := fun i : ℕ => (minus_one_coefficient_continuous d i).continuousAt (x := (-1 : ℂ))
  have hne : ∀ᶠ z : ℂ in 𝓝 (-1 : ℂ), (minusOnePolynomial d z).coeff 4 ≠ 0 :=
    (hcoeff 4).eventually (isOpen_ne.mem_nhds hlead)
  have hd : ∀ᶠ z : ℂ in 𝓝 (-1 : ℂ), (minusOnePolynomial d z).natDegree = 4 := by
    filter_upwards [hne] with z hz
    exact natDegree_eq_of_le_of_coeff_ne_zero (minus_one_degree_le d z) hz
  apply root_section_tendsto_zero (fun i hi => hcoeff i) hlead
    (fun i hi => by rw [minus_one_zero,coeff_C_mul,coeff_X_pow]; simp [ne_of_lt hi]) hd
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with z hz
  change (minusOnePolynomial d z).eval ((z+1)*y k z) = 0
  rw [minus_one_rescaling,hy.quartic k z hz,mul_zero]

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
