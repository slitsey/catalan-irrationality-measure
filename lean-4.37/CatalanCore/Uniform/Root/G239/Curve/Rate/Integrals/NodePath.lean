module
public import Mathlib
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Complex Set

noncomputable def nodePath (a b : ℝ) (w : ℂ) (s : ℝ) : ℂ :=
  w+((s : ℂ)-1/2)*((b-a : ℝ) : ℂ)+((s : ℂ)-1/2)^2*(2*((a+b : ℝ) : ℂ)-4*w)
noncomputable def nodePathDerivative (a b : ℝ) (w : ℂ) (s : ℝ) : ℂ :=
  ((b-a : ℝ) : ℂ)+2*((s : ℂ)-1/2)*(2*((a+b : ℝ) : ℂ)-4*w)

theorem nodePath_zero (a b : ℝ) (w : ℂ) : nodePath a b w 0 = (a : ℂ) := by
  unfold nodePath
  push_cast
  ring

theorem nodePath_one (a b : ℝ) (w : ℂ) : nodePath a b w 1 = (b : ℂ) := by
  unfold nodePath
  push_cast
  ring

theorem nodePath_half (a b : ℝ) (w : ℂ) : nodePath a b w (1/2) = w := by
  simp [nodePath]

theorem continuous_nodePath (a b : ℝ) (w : ℂ) : Continuous (nodePath a b w) := by
  unfold nodePath
  fun_prop

theorem nodePath_hasDerivAt (a b : ℝ) (w : ℂ) (s : ℝ) :
    HasDerivAt (nodePath a b w) (nodePathDerivative a b w s) s := by
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ)-1/2) 1 s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).sub_const (1/2 : ℂ)
  convert ((hasDerivAt_const s w).add (hd.mul_const ((b-a : ℝ) : ℂ))).add
    ((hd.pow 2).mul_const (2*((a+b : ℝ) : ℂ)-4*w)) using 1 <;>
    first | rfl | (dsimp [nodePath,nodePathDerivative]; ring)

theorem nodePath_im (a b : ℝ) (w : ℂ) (s : ℝ) :
    (nodePath a b w s).im = 4*w.im*s*(1-s) := by
  simp [nodePath,pow_two,Complex.mul_im,Complex.mul_re]
  ring

theorem nodePath_upper (a b : ℝ) {w : ℂ} (hw : 0 < w.im) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < (nodePath a b w s).im := by
  rw [nodePath_im]
  exact mul_pos (mul_pos (mul_pos (by norm_num) hw) hs.1) (sub_pos.mpr hs.2)

theorem nodePath_nonzero_poles (a b : ℝ) {w : ℂ} (hw : 0 < w.im)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    nodePath a b w s ≠ 0 ∧ nodePath a b w s ≠ 1 := by
  by_cases h0 : s = 0
  · subst s
    rw [nodePath_zero]
    exact ⟨by exact_mod_cast ha0,by exact_mod_cast ha1⟩
  by_cases h1 : s = 1
  · subst s
    rw [nodePath_one]
    exact ⟨by exact_mod_cast hb0,by exact_mod_cast hb1⟩
  have hi := nodePath_upper a b hw ⟨lt_of_le_of_ne hs.1 (Ne.symm h0),lt_of_le_of_ne hs.2 h1⟩
  constructor <;> intro he <;> simp [he] at hi

#print axioms nodePath_hasDerivAt
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
