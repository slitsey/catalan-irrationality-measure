module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.BoundaryValues
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SeamDefs
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem exp_conjugate_sub (m : ℝ) (a b : ℂ) :
    Complex.exp ((m : ℂ) * (star a - b)) =
      (Real.exp (m * (a.re-b.re)) : ℂ) *
        Complex.exp ((-(m * (a.im+b.im)) : ℝ) * Complex.I) := by
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.star_def] <;> ring

/-- The free-swap gauge is the inverse of the common gap character. -/
theorem freePhase_eq_gapPhase_inv {P : Parameters} (C : Curve P) (j : ℕ) :
    freePhase C j = (gapPhase C j)⁻¹ := by
  let y : ℝ := (C.cb+C.s₁)/2
  have hcb0 : C.cb < 0 := C.order.2.2.1
  have hs0 : 0 < C.s₁ := C.order.2.2.2.1
  have hy : y ∈ C.interval 3 := by change C.cb < y ∧ y < C.s₁; dsimp [y]; constructor <;> linarith
  have hcb : C.cb ∈ closure (C.interval 3) := by
    rw [interval_closure]
    change C.cb ∈ Icc C.cb C.s₁
    exact ⟨le_rfl,by linarith⟩
  have hp := imaginary_pair_eq_closure C 3 0 hcb (subset_closure hy)
  have hv := imaginary_sums C 3 y hy 0
  have hs : (C.g 0 C.cb).im + (C.g 1 C.cb).im = -(C.g 2 ((1+C.m₁)/2)).im := by
    simp [Ends.sheet,Equiv.swap_apply_def] at hp
    simp [sums,Ends.sheet,Equiv.swap_apply_def] at hv
    dsimp [imaginary,coefficient] at hp hv
    push_cast at hv
    linarith
  have hre : (C.g 0 C.cb).re - (C.g 1 C.cb).re = 0 := by
    simpa only [Complex.sub_re] using C.g_cb
  have he : star (C.g 0 C.cb) - C.g 1 C.cb =
      ((C.g 2 ((1+C.m₁)/2)).im : ℂ) * Complex.I := by
    apply Complex.ext
    · simpa [Complex.star_def,Complex.mul_re] using hre
    · simp only [Complex.sub_im,Complex.star_def,Complex.conj_im,
        Complex.mul_I_im,Complex.ofReal_re]
      linarith
  rw [freePhase,he,gapPhase,← Complex.exp_neg]
  congr 1
  push_cast
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
