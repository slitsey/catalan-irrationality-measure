module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SaturatedCore
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.PreimagePhase
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.DiagonalPhases
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Factors
@[expose] public section
set_option autoImplicit false
open Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem star_sub_self_im (z : ℂ) : star z-z = ((-2*z.im : ℝ) : ℂ)*Complex.I := by
  apply Complex.ext <;> simp [Complex.star_def] <;> ring

theorem saturated_imaginary {P : Parameters} (C : Curve P) {x : ℝ} (hx : x ∈ C.interval 2) :
    (C.g 0 x).im = -(C.g 2 ((1+C.m₁)/2)).im-(P.g0/P.n0 : ℝ)*Real.pi+(P.g0/P.n0 : ℝ)*angle x ∧
    (C.g 1 x).im = (P.g0/P.n0 : ℝ)*Real.pi-(P.g0/P.n0 : ℝ)*angle x := by
  have h0 := g_im_sums C 2 x hx 0
  have h1 := g_im_sums C 2 x hx 1
  simp [sums,Ends.sheet,coefficient,imaginary] at h0 h1
  constructor <;> linarith

theorem slit_zpow_phase {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (k : ℤ) :
    Beta.z₂ x^k = Complex.exp ((k : ℂ)*(angle x : ℂ)*Complex.I) := by
  simpa only [norm_zpow,Beta.norm_z₂_eq_one hx,one_zpow,Complex.ofReal_one,one_mul] using z₂_zpow_polar x k

theorem saturated_nominal_first {P : Parameters} (hP : Admissible P) (C : Curve P) (j : ℕ)
    {x : ℝ} (hx : x ∈ C.interval 2) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 0 x))*Beta.z₂ x^(2*(Beta.nominal P j).g) = (gapPhase C j)⁻¹^2 := by
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hP.1
  have hnc : (P.n0 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hP.1
  have hslit : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le,by linarith [hx.2,C.order.2.2.1]⟩
  obtain ⟨h0,h1⟩ := saturated_imaginary C hx
  rw [slit_zpow_phase hslit,← Complex.exp_add,star_sub_self_im]
  have he : ((P.n0*j : ℝ) : ℂ)*(((-2*(C.g 0 x).im : ℝ) : ℂ)*Complex.I) +
      ((2*(Beta.nominal P j).g : ℤ) : ℂ)*(angle x : ℂ)*Complex.I =
      ((2*(P.n0*j : ℝ)*(C.g 2 ((1+C.m₁)/2)).im : ℝ) : ℂ)*Complex.I +
      (P.g0*j : ℕ)*(2*(Real.pi : ℂ)*Complex.I) := by
    rw [h0]
    simp only [Beta.nominal,Parameters.g]
    push_cast
    field_simp [hn,hnc]
    ring
  rw [he,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,mul_one,gapPhase,← Complex.exp_neg,← Complex.exp_natCast_mul 2]
  congr 1
  push_cast
  ring

theorem saturated_nominal_second {P : Parameters} (hP : Admissible P) (C : Curve P) (j : ℕ)
    {x : ℝ} (hx : x ∈ C.interval 2) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 x)-C.g 1 x))*(star (Beta.z₂ (x : ℂ)))^(2*(Beta.nominal P j).g) = 1 := by
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hP.1
  have hnc : (P.n0 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hP.1
  have hslit : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le,by linarith [hx.2,C.order.2.2.1]⟩
  have hq : star (Beta.z₂ (x : ℂ)) = (Beta.z₂ x)⁻¹ := eq_inv_of_mul_eq_one_left (preimage_star_mul hslit)
  obtain ⟨h0,h1⟩ := saturated_imaginary C hx
  rw [hq,_root_.inv_zpow,← _root_.zpow_neg,slit_zpow_phase hslit,← Complex.exp_add,star_sub_self_im]
  have he : ((P.n0*j : ℝ) : ℂ)*(((-2*(C.g 1 x).im : ℝ) : ℂ)*Complex.I) +
      ((-(2*(Beta.nominal P j).g) : ℤ) : ℂ)*(angle x : ℂ)*Complex.I =
      (-((P.g0*j : ℕ) : ℤ) : ℤ)*(2*(Real.pi : ℂ)*Complex.I) := by
    rw [h1]
    simp only [Beta.nominal,Parameters.g]
    push_cast
    field_simp [hn,hnc]
    ring
  rw [he,Complex.exp_int_mul_two_pi_mul_I]

theorem saturated_tuple_phases {P : Parameters} (hP : Admissible P) (C : Curve P) (j : ℕ) (o : Offset P)
    {x : ℝ} (hx : x ∈ C.interval 2) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 0 x))*Beta.z₂ x^(2*(Beta.tuple P j o).g) =
      (gapPhase C j)⁻¹^2*Beta.z₂ x^(2*(offset P o).g) ∧
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 x)-C.g 1 x))*(star (Beta.z₂ (x : ℂ)))^(2*(Beta.tuple P j o).g) =
      (star (Beta.z₂ (x : ℂ)))^(2*(offset P o).g) := by
  have hg : 2*(Beta.tuple P j o).g = 2*(Beta.nominal P j).g+2*(offset P o).g := by
    rw [StepsProof.tuple_add_offset]
    dsimp only [StepsProof.addTuple,offset]
    ring
  constructor
  · rw [hg,zpow_add₀ (Beta.z₂_ne_zero _),← mul_assoc,saturated_nominal_first hP C j hx]
  · rw [hg,zpow_add₀ (star_ne_zero.mpr (Beta.z₂_ne_zero _)),← mul_assoc,saturated_nominal_second hP C j hx,one_mul]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

