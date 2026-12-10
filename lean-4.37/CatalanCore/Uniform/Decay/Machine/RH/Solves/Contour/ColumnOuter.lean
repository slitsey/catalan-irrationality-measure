module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OuterRatios
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ColumnBand
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem exp_star_pair_factor (n : ℝ) (z w : ℂ) :
    Complex.exp ((n : ℂ)*star z)*Complex.exp ((n : ℂ)*star w) =
      Complex.exp ((n : ℂ)*(star (z+w)-(z+w)))*Complex.exp ((n : ℂ)*z)*Complex.exp ((n : ℂ)*w) := by
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [star_add]
  ring

theorem column_band_outer_product {P : Parameters} (C : Curve P) (j : ℕ)
    {x : ℝ} (hx : x ∈ C.interval 4) :
    outerSide C j false x 2 2 * outerSide C j false x 3 3 = gapPhase C j ^ 2 *
      (outerSide C j true x 2 2 * outerSide C j true x 3 3) := by
  have hs := g_im_sums C 4 x hx 2
  have him : (C.g 2 x+C.g 3 x).im = (C.g 2 ((1+C.m₁)/2)).im := by
    simpa [sums,Ends.sheet,Equiv.swap_apply_def,imaginary,coefficient] using hs
  have he := exp_star_shift_pi (P.n0*j) (C.g 2 x+C.g 3 x) (C.g 2 ((1+C.m₁)/2)).im 0 (by simpa using him)
  have hh : Complex.exp ((P.n0*j : ℝ)*(star (C.g 2 x+C.g 3 x)-(C.g 2 x+C.g 3 x))) = gapPhase C j ^ 2 := by
    simp only [Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast] at he ⊢
    rw [he,gapPhase,← Complex.exp_natCast_mul 2]
    congr 1
    push_cast
    ring
  have hf := exp_star_pair_factor (P.n0*j : ℝ) (C.g 2 x) (C.g 3 x)
  rw [hh] at hf
  simpa [outerSide,mul_assoc] using hf

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
