module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RowBand
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawNorms
@[expose] public section
set_option autoImplicit false
open Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem columnProduct_real (p : Beta.Tuple) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    columnProduct p x = (‖columnProduct p x‖ : ℂ) := by
  have hc : 1-(x : ℂ) = ((1-x : ℝ) : ℂ) := by push_cast; rfl
  have ha := real_zpow_positive x h0 p.b
  have hb : (1-(x : ℂ))^p.q = (‖(1-(x : ℂ))^p.q‖ : ℂ) := by
    rw [hc]
    exact real_zpow_positive _ (sub_pos.mpr h1) _
  calc
    columnProduct p x = (‖(x : ℂ)^p.b‖ : ℂ)*(‖(1-(x : ℂ))^p.q‖ : ℂ) := congrArg₂ (fun u v : ℂ => u*v) ha hb
    _ = _ := by simp [columnProduct,Complex.ofReal_mul]

theorem nominal_column_band {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) {x : ℝ} (hx : x ∈ C.interval 4) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 2 x)-C.g 3 x)) * columnProduct (Beta.nominal P j) x = gapPhase C j := by
  have h0 : 0 < x := lt_trans C.order.2.2.2.1 hx.1
  have h1 : x < 1 := lt_trans hx.2 C.order.2.2.2.2.2.1
  have hs := g_im_sums C 4 x hx 2
  have him : (C.g 2 x).im+(C.g 3 x).im = (C.g 2 ((1+C.m₁)/2)).im := by
    simpa [sums,Ends.sheet,Equiv.swap_apply_def,imaginary,coefficient] using hs
  have hp := columnProduct_real (Beta.nominal P j) h0 h1
  have hz : Complex.exp ((P.n0*j : ℝ)*(star (C.g 2 x)-C.g 3 x))*columnProduct (Beta.nominal P j) x =
      ((Real.exp ((P.n0*j : ℝ)*((C.g 2 x).re-(C.g 3 x).re))*‖columnProduct (Beta.nominal P j) x‖ : ℝ) : ℂ)*gapPhase C j := by
    rw [exp_conjugate_sub,him]
    conv_lhs => rw [hp]
    simp only [gapPhase]
    push_cast
    ring
  apply positive_polar_unique _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (gapPhase C j) _
    (by simp [gapPhase,Complex.norm_exp]) hz
  rw [normalized_column_norm hP C j h0 h1,(C.real_signs hP).2.2.1 x hx,mul_zero,Real.exp_zero]

theorem physical_column_band {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) (o : Offset P) {x : ℝ} (hx : x ∈ C.interval 4) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 2 x)-C.g 3 x)) * columnProduct (Beta.tuple P j o) x =
      gapPhase C j*offsetColumn P o x := by
  have h0 : 0 < x := lt_trans C.order.2.2.2.1 hx.1
  have h1 : x < 1 := lt_trans hx.2 C.order.2.2.2.2.2.1
  have hz : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h0
  have hone : 1-(x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (sub_pos.mpr h1)
  rw [columnProduct_tuple P j o hz hone,← mul_assoc,nominal_column_band hP C j hx]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

