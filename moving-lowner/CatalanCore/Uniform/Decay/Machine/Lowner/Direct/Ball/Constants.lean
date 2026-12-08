module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Operations
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Fast.Packing

def Ball.rational (bits : ℕ) (z : ℚ×ℚ) : Ball :=
  let re := (z.1*(2^bits : ℚ)).floor
  let im := (z.2*(2^bits : ℚ)).floor
  ⟨⟨.constant ⟨re,im⟩,0,bits⟩,
    |z.1-(re : ℚ)/2^bits|+|z.2-(im : ℚ)/2^bits|,by positivity⟩

def Ball.inflate (p : Ball) (r : ℚ) (hr : 0≤r) : Ball :=
  ⟨p.poly,p.rad+r,add_nonneg p.rad_nonneg hr⟩

theorem Ball.rational_contains (bits : ℕ) (z : ℚ×ℚ) (u : ℂ) :
    (Ball.rational bits z).Contains u ((z.1 : ℂ)+(z.2 : ℂ)*Complex.I) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Ball.rational,Ball.eval,Laurent.eval,Circuit.evaluate,
    GaussianInt.toComplex_def',pow_zero,div_one]
  have he (r i : ℤ) : ((r : ℂ)+(i : ℂ)*Complex.I)/(2^bits : ℂ)=
      Complex.ofReal ((r : ℝ)/(2^bits : ℝ))+Complex.ofReal ((i : ℝ)/(2^bits : ℝ))*Complex.I := by
    push_cast
    ring
  rw [he]
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
    zero_mul,sub_zero,add_zero,zero_add]
  simp [Rat.cast_add,Rat.cast_abs,Rat.cast_sub,Rat.cast_div]

theorem Ball.inflate_contains (p : Ball) (r : ℚ) (hr : 0≤r) (u z w : ℂ)
    (hz : p.Contains u z) (hw : ‖w-z‖ ≤ (r : ℝ)) :
    (p.inflate r hr).Contains u w := by
  change ‖w-p.eval u‖ ≤ ((p.rad+r : ℚ) : ℝ)
  rw [Rat.cast_add]
  have he : w-p.eval u=(w-z)+(z-p.eval u) := by ring
  rw [he]
  change ‖z-p.eval u‖ ≤ (p.rad : ℝ) at hz
  exact (norm_add_le _ _).trans (by linarith)

theorem Ball.rational_encloses (bits : ℕ) (z : ℚ×ℚ) (a h : ℚ) :
    Ball.Encloses a h (Ball.rational bits z) (fun _ => (z.1 : ℂ)+(z.2 : ℂ)*Complex.I) := by
  intro t ht u hu he
  exact Ball.rational_contains bits z u

end CatalanCore.Uniform.Decay.Machine.Direct
