module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.RuntimeSound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Fast.Packing

/-- A Laurent polynomial, stored as an exact packed Gaussian-integer circuit,
divided by `2^bits * u^pole`. Circuits multiply by Kronecker packing. -/
structure Laurent where
  numerator : Circuit
  pole : ℕ
  bits : ℕ

noncomputable def Laurent.eval (p : Laurent) (u : ℂ) : ℂ :=
  p.numerator.evaluate GaussianInt.toComplex u / (2^p.bits : ℂ) / u^p.pole

def Laurent.mass (p : Laurent) : ℚ := (circuitMass p.numerator : ℚ)/2^p.bits

def Laurent.mul (p q : Laurent) : Laurent :=
  ⟨.multiply p.numerator q.numerator,p.pole+q.pole,p.bits+q.bits⟩

def Laurent.neg (p : Laurent) : Laurent :=
  ⟨.multiply (.constant (-1)) p.numerator,p.pole,p.bits⟩

def Laurent.lift (p : Laurent) (pole bits : ℕ) : Circuit :=
  .multiply (.constant ((2^(bits-p.bits) : ℕ) : GaussianInt))
    (.multiply p.numerator (.power .indeterminate (pole-p.pole)))

def Laurent.add (p q : Laurent) : Laurent :=
  let pole := max p.pole q.pole
  let bits := max p.bits q.bits
  ⟨.add (p.lift pole bits) (q.lift pole bits),pole,bits⟩

def Laurent.sub (p q : Laurent) : Laurent := p.add q.neg

structure Ball where
  poly : Laurent
  rad : ℚ
  rad_nonneg : 0 ≤ rad

noncomputable def Ball.eval (p : Ball) (u : ℂ) : ℂ := p.poly.eval u
def Ball.mass (p : Ball) : ℚ := p.poly.mass
def Ball.bound (p : Ball) : ℚ := p.mass+p.rad

/-- The sole function-level interface: every unit-circle representation of
each real point of the piece is enclosed. -/
def Ball.Encloses (a h : ℚ) (p : Ball) (f : ℝ → ℂ) : Prop :=
  ∀ t ∈ Set.Icc (a : ℝ) ((a+h : ℚ) : ℝ), ∀ u : ℂ, ‖u‖=1 →
    (t : ℂ)=(a : ℂ)+(h : ℂ)/2+(h : ℂ)*(u+u⁻¹)/4 →
    ‖f t-p.eval u‖ ≤ (p.rad : ℝ)

def Laurent.one : Laurent := ⟨.constant 1,0,0⟩
def Laurent.zero : Laurent := ⟨.constant 0,0,0⟩

/-- The proposed residual check; all cancellation is read by packed mass. -/
def residual (v : Laurent) (D S : Ball) : Laurent :=
  Laurent.one.sub ((v.mul v).mul (D.poly.mul D.poly) |>.mul S.poly)

end CatalanCore.Uniform.Decay.Machine.Direct
