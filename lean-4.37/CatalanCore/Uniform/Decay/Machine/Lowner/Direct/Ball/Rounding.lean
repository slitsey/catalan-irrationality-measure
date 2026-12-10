module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Operations
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Fast.Packing

/-- Balanced readout is only a candidate constructor. Soundness uses the exact
packed mass of its difference, so no decoding assumption enters the theorem. -/
def balancedCoefficients (base : ℤ) : ℕ → ℤ → ℤ → List (ℤ×ℤ)
  | 0,_,_ => []
  | n+1,re,im =>
    let r := (re+base/2)%base-base/2
    let i := (im+base/2)%base-base/2
    (r,i)::balancedCoefficients base n ((re-r)/base) ((im-i)/base)

def Laurent.roundBits (bits : ℕ) (p : Laurent) : Laurent :=
  if p.bits ≤ bits then p else
    let width := magnitudeBits p.numerator.cap+2
    let base : ℕ := 2^width
    let packed := p.numerator.evaluate (RingHom.id _) (base : GaussianInt)
    let cs := balancedCoefficients base (p.numerator.degreeBound+1) packed.re packed.im
    let divisor : ℤ := 2^(p.bits-bits)
    let rounded := cs.map (fun c => ((c.1+divisor/2)/divisor,(c.2+divisor/2)/divisor))
    ⟨coefficientCircuit rounded,p.pole,bits⟩

def Ball.roundBits (bits : ℕ) (p : Ball) : Ball :=
  if p.poly.bits ≤ bits then p else p.roundTo (p.poly.roundBits bits)

theorem Ball.roundBits_encloses {a h : ℚ} {p : Ball} {f : ℝ → ℂ}
    (hf : Ball.Encloses a h p f) (bits : ℕ) : Ball.Encloses a h (p.roundBits bits) f := by
  unfold Ball.roundBits
  split
  · exact hf
  · exact Ball.roundTo_encloses hf _

end CatalanCore.Uniform.Decay.Machine.Direct
