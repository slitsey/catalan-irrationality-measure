module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Rounding
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Fast.Packing

structure CoefficientData where
  pole : ℕ
  bits : ℕ
  coefficients : List (ℤ×ℤ)

def CoefficientData.poly (p : CoefficientData) : Laurent :=
  ⟨coefficientCircuit p.coefficients,p.pole,p.bits⟩
def CoefficientData.symmetricCheck (p : CoefficientData) : Bool :=
  decide (p.coefficients.length=2*p.pole+1 ∧ p.coefficients.reverse=p.coefficients)

def Laurent.readout (p : Laurent) : CoefficientData :=
  let width := magnitudeBits p.numerator.cap+2
  let base : ℕ := 2^width
  let packed := p.numerator.evaluate (RingHom.id _) (base : GaussianInt)
  let cs := balancedCoefficients base (p.numerator.degreeBound+1) packed.re packed.im
  let pole := max p.pole (cs.length-1-p.pole)
  let coefficients := List.ofFn (fun i : Fin (2*pole+1) =>
    if i.val < pole-p.pole then (0,0) else cs.getD (i.val-(pole-p.pole)) (0,0))
  ⟨pole,p.bits,coefficients⟩

def Ball.readout (p : Ball) : CoefficientData×Ball :=
  let d := p.poly.readout
  (d,p.roundTo d.poly)

theorem Ball.readout_encloses {a h : ℚ} {p : Ball} {f : ℝ → ℂ}
    (hf : Ball.Encloses a h p f) : Ball.Encloses a h p.readout.2 f :=
  Ball.roundTo_encloses hf _

def chebyshevWeight (h : ℚ) (n : ℕ) : ℚ :=
  h/2*(1+(-1:ℚ)^n)/(1-(n:ℚ)^2)

def CoefficientData.integral (p : CoefficientData) (h : ℚ) : ℚ×ℚ :=
  let terms := p.coefficients.zipIdx
  let sums := terms.foldl (fun acc c =>
    let weight := chebyshevWeight h (Int.ofNat c.2-Int.ofNat p.pole).natAbs
    (acc.1+(c.1.1:ℚ)*weight,acc.2+(c.1.2:ℚ)*weight)) ((0:ℚ),(0:ℚ))
  (sums.1/2^p.bits,sums.2/2^p.bits)

def pieceError (h delta : ℚ) (Kv : Ball) : ℚ :=
  h*(Kv.rad+Kv.bound*delta/(1-delta))

end CatalanCore.Uniform.Decay.Machine.Direct
