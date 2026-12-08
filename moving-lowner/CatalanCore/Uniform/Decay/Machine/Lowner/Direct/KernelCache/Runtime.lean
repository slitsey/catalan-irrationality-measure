module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Types
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Kernel
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open Kernel

def centreMass (z : ℤ×ℤ) : ℕ := z.1.natAbs+z.2.natAbs

/-- Homogeneous Horner, simultaneously returning the denominator power.
Only Gaussian packed integer additions and multiplications occur here. -/
def horner (z d : ℤ×ℤ) : List ((ℤ×ℤ)×ℚ) → (ℤ×ℤ)×(ℤ×ℤ)
  | [] => ((0,0),(1,0))
  | c::cs =>
    let tail := horner z d cs
    (cadd (cmul c.1 tail.2) (cmul z tail.1),cmul d tail.2)

def massHorner (z d : ℕ) : List ((ℤ×ℤ)×ℚ) → ℕ×ℕ
  | [] => (0,1)
  | c::cs =>
    let tail := massHorner z d cs
    (centreMass c.1*tail.2+z*tail.1,d*tail.2)

def align (p : Kernel.Poly) (width bits pole : ℕ) : ℤ×ℤ :=
  let c := p.load width
  let scale : ℤ := (2^(bits-p.bits+width*(pole-p.pole)) : ℕ)
  (c.1*scale,c.2*scale)

/-- Separate small rational error check: sum the monomial product-radius
bounds. It never reads the mass of an intermediate Horner polynomial. -/
def radius (p : KernelCache) (z d : Kernel.Poly) : ℚ :=
  let degree := p.coefficients.length-1
  let mz := z.mass
  let md := d.mass
  let scale : ℚ := 2^p.bits
  ((p.coefficients.zipIdx).map (fun (c,j) =>
    let m : ℚ := (centreMass c.1 : ℚ)/scale
    (m+c.2)*(mz+z.radius)^j*(md+d.radius)^(degree-j)-m*mz^j*md^(degree-j))).sum

/-- Raw packed centre plus its independently propagated radius. Input path
polynomials may have different scales/poles; alignment happens only once. -/
def homogeneous (p : KernelCache) (z d : Kernel.Poly) : Kernel.Poly :=
  let degree := p.coefficients.length-1
  let bits := max z.bits d.bits
  let pole := max z.pole d.pole
  let mz := z.integerMass*2^(bits-z.bits)
  let md := d.integerMass*2^(bits-d.bits)
  let cap := (massHorner mz md p.coefficients).1
  let width := Nat.log2 cap+3
  let outputPole := degree*pole
  let count := 2*outputPole+1
  let depth := Nat.log2 count+1
  let value := (horner (align z width bits pole) (align d width bits pole) p.coefficients).1
  let padding : ℤ := (Kernel.offset width depth : ℕ)
  { width := width
    depth := depth
    bits := p.bits+degree*bits
    pole := outputPole
    count := count
    packed := ((value.1+padding).toNat,(value.2+padding).toNat)
    radius := p.radius z d }

def one : Kernel.Poly := ⟨2,0,0,0,1,(3,2),0⟩

def compose (p : KernelCache) (z : Kernel.Poly) : Kernel.Poly := p.homogeneous z one

end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
