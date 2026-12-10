module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Kernel
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Readout
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Fast.Packing

/-- Compact offset digits. The numeric checker reads these two Nats directly;
`meaning` exists only for the function-level soundness theorem. -/
structure PackedV where
  width : ℕ
  depth : ℕ
  pole : ℕ
  bits : ℕ
  data : ℕ×ℕ

def PackedV.kernel (v : PackedV) : Kernel.Poly :=
  ⟨v.width,v.depth,v.bits,v.pole,2*v.pole+1,v.data,0⟩

def offsetDigits (width : ℕ) : ℕ → ℕ → List ℤ
  | 0,_ => []
  | n+1,x => (((x%2^width : ℕ):ℤ)-((2^(width-1) : ℕ):ℤ))::offsetDigits width n (x/2^width)

def PackedV.meaning (v : PackedV) : Laurent :=
  let cs := (offsetDigits v.width (2^v.depth) v.data.1).zip
    (offsetDigits v.width (2^v.depth) v.data.2)
  ⟨coefficientCircuit cs,v.pole,v.bits⟩

noncomputable def PackedV.eval (v : PackedV) (u : ℂ) : ℂ := v.meaning.eval u
@[simp] theorem PackedV.meaning_eval (v : PackedV) (u : ℂ) : v.meaning.eval u=v.eval u := rfl
instance : Coe PackedV Laurent := ⟨PackedV.meaning⟩

/-- Compatibility for old data constructors; new row emitters use the packed
constructor directly. This conversion is never the new numeric hot path. -/
def PackedV.ofLaurent (p : Laurent) : PackedV :=
  let pole := max p.pole p.numerator.degreeBound
  let depth := (2*pole+1).log2+1
  let width := magnitudeBits p.numerator.cap+2
  let base : ℕ := 2^width
  let z := p.numerator.evaluate (RingHom.id _) (base:GaussianInt)*
    ((base^(pole-p.pole) : ℕ):GaussianInt)
  let off := Kernel.offset width depth
  ⟨width,depth,pole,p.bits,((z.re+(off:ℤ)).toNat,(z.im+(off:ℤ)).toNat)⟩

instance : Coe Laurent PackedV := ⟨PackedV.ofLaurent⟩

def PackedV.readout (v : PackedV) : CoefficientData := v.meaning.readout
def PackedV.sub (v : PackedV) (q : Laurent) : Laurent := v.meaning.sub q

end CatalanCore.Uniform.Decay.Machine.Direct
