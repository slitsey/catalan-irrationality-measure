module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.PhaseSums
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LensReal
@[expose] public section
set_option autoImplicit false
open Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

/-- The same free-swap exponential occurs throughout all three free slit intervals. -/
theorem free_pair_exponent {P : Parameters} (C : Curve P) (j : ℕ) (I : Fin 9)
    (hI : I = 3 ∨ I = 4 ∨ I = 5) {x : ℝ} (hx : x ∈ C.interval I) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 1 x)) = freePhase C j ∧
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 x)-C.g 0 x)) = freePhase C j := by
  have ho := C.order
  have hfree : x ∈ Icc C.cb 1 := by
    rcases hI with rfl | rfl | rfl <;> change _ < x ∧ x < _ at hx <;>
      constructor <;> linarith [hx.1,hx.2,ho.2.2.2.1,ho.2.2.2.2.1,ho.2.2.2.2.2.1]
  have hslit : x ∈ Icc (-1 : ℝ) 1 := ⟨le_trans ho.2.1.le hfree.1,hfree.2⟩
  have hre : (C.g 0 x).re-(C.g 1 x).re = 0 := by
    have hh := C.lensPhase_eq_zero_on_free x hfree
    rw [C.lensPhase_eq_real_diff hslit] at hh
    simp only [Complex.sub_re] at hh
    linarith
  have hs := g_im_sums C I x hx 0
  have him : (C.g 0 x).im+(C.g 1 x).im = -(C.g 2 ((1+C.m₁)/2)).im := by
    rcases hI with rfl | rfl | rfl <;>
      simpa [sums,Ends.sheet,Equiv.swap_apply_def,coefficient,imaginary] using hs
  have hcb := C.g_cb
  simp only [Complex.sub_re] at hcb
  have h0 : star (C.g 0 x)-C.g 1 x = star (C.g 0 C.cb)-C.g 1 C.cb := by

    have hh := imaginary_pair_eq_closure C 3 0 (x := C.cb) (y := (C.cb+C.s₁)/2)
    have hcbmem : C.cb ∈ closure (C.interval 3) := by
      rw [interval_closure]; change C.cb ∈ Icc C.cb C.s₁; exact ⟨le_rfl,le_trans ho.2.2.1.le ho.2.2.2.1.le⟩
    have hp := hh hcbmem (subset_closure (show (C.cb+C.s₁)/2 ∈ C.interval 3 by change _ < _ ∧ _ < _; constructor <;> linarith [ho.2.2.1,ho.2.2.2.1]))
    have hv := g_im_sums C 3 ((C.cb+C.s₁)/2) (by change _ < _ ∧ _ < _; constructor <;> linarith [ho.2.2.1,ho.2.2.2.1]) 0
    simp [imaginary,coefficient,Ends.sheet,Equiv.swap_apply_def] at hp
    simp [sums,imaginary,coefficient,Ends.sheet,Equiv.swap_apply_def] at hv
    push_cast at hv

    apply Complex.ext <;> simp [Complex.star_def] <;> linarith
  have h1 : star (C.g 1 x)-C.g 0 x = star (C.g 0 x)-C.g 1 x := by

    apply Complex.ext <;> simp [Complex.star_def] <;> linarith
  exact ⟨by rw [h0]; rfl,by rw [h1,h0]; rfl⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams


