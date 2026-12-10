module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Constants
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Rounding
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Arithmetic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Fast.Packing

def Ball.circleSum : Ball :=
  ⟨⟨.add (.power .indeterminate 2) (.constant 1),1,0⟩,0,le_rfl⟩

theorem Ball.circleSum_contains (u : ℂ) (hu : u≠0) :
    Ball.circleSum.Contains u (u+u⁻¹) := by
  have he : Ball.circleSum.eval u=u+u⁻¹ := by
    simp only [Ball.circleSum,Ball.eval,Laurent.eval,Circuit.evaluate,pow_zero,pow_one,
      map_one,div_one]
    field_simp
  unfold Ball.Contains
  rw [he]
  simp [Ball.circleSum]

def Ball.time (bits : ℕ) (a h : ℚ) : Ball :=
  (Ball.rational bits (a+h/2,0)).add
    ((Ball.rational bits (h/4,0)).mul Ball.circleSum)

theorem Ball.time_encloses (bits : ℕ) (a h : ℚ) :
    Ball.Encloses a h (Ball.time bits a h) (fun t => (t : ℂ)) := by
  intro t ht u hu he
  have hu0 : u≠0 := by intro hz; simpa [hz] using hu
  have hc := Ball.rational_contains bits (a+h/2,0) u
  have hh := Ball.rational_contains bits (h/4,0) u
  simp only [Rat.cast_zero,zero_mul,add_zero] at hc hh
  have hm := Ball.mul_contains _ _ _ _ _ hu hh (Ball.circleSum_contains u hu0)
  have ha := Ball.add_contains _ _ _ _ _ hu0 hc hm
  have htval : ((a+h/2 : ℚ) : ℂ)+((h/4 : ℚ) : ℂ)*(u+u⁻¹)=(t : ℂ) := by
    push_cast
    rw [he]
    ring
  rw [htval] at ha
  exact ha

/-- One concrete implementation, with fixed precision and certified rounding
after each operation. Every row uses the same arithmetic. -/
def packedArithmetic (bits : ℕ) : Arithmetic where
  rational q := Ball.rational bits (q,0)
  imaginary := Ball.rational bits (0,1)
  time := Ball.time bits
  add p q := (p.add q).roundBits bits
  neg p := p.neg.roundBits bits
  mul p q := (p.mul q).roundBits bits

theorem packedArithmetic_sound (bits : ℕ) : (packedArithmetic bits).Sound where
  rational a h q := by
    simpa [packedArithmetic] using Ball.rational_encloses bits (q,0) a h
  imaginary a h := by
    simpa [packedArithmetic] using Ball.rational_encloses bits (0,1) a h
  time a h := Ball.time_encloses bits a h
  add a h p q f g hp hq := Ball.roundBits_encloses (Ball.add_encloses hp hq) bits
  neg a h p f hp := Ball.roundBits_encloses (Ball.neg_encloses hp) bits
  mul a h p q f g hp hq := Ball.roundBits_encloses (Ball.mul_encloses hp hq) bits

#print axioms packedArithmetic_sound
end CatalanCore.Uniform.Decay.Machine.Direct
