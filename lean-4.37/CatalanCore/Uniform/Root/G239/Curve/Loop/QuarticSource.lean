module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Compact
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Program

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

structure Normalized where
  a1 : Poly
  a2 : Poly
  a3 : Poly
  b1 : Poly
  b2 : Poly

def Normalized.toData (d : Normalized) : NormalizedData Poly := ⟨d.a1,d.a2,d.a3,d.b1,d.b2⟩
def Poly.integer (n : ℤ) : Poly := Poly.constant (n,0)

def polyOperations (bases : Powers) (width : ℕ) : Operations Poly where
  constant := fun z den => Poly.constant z den
  add := Poly.add bases width
  neg := Poly.neg
  mul := Poly.mul
  coordinate := Poly.halfCoordinate width
  normalize := id

def addLists (bases : Powers) (width : ℕ) : List Poly → List Poly → List Poly :=
  Program.addLists (polyOperations bases width)
def scaleList (a : Poly) (p : List Poly) : List Poly := p.map (fun b => a.mul b)
def multiplyLists (bases : Powers) (width : ℕ) : List Poly → List Poly → List Poly :=
  Program.multiplyLists (polyOperations bases width)
def sourceCoefficients (bases : Powers) (width : ℕ) (d : Normalized) :
    Poly → Poly → Poly → Poly → List (List Poly) :=
  Program.sourceCoefficients (polyOperations bases width) d.toData
def yTaylorCoefficients (bases : Powers) (width ell : ℕ) (yw : Poly) :
    List (List Poly) → ℕ → List Poly :=
  Program.yTaylorCoefficients (polyOperations bases width) ell yw
def cubicFactorPacked (bases : Powers) (width : ℕ) : Poly → Poly :=
  Program.cubicFactor (polyOperations bases width)
def activeDerivativePacked (bases : Powers) (width : ℕ) (d : Normalized) :
    Poly → Poly → Poly → Poly → Poly → Poly → Poly → Poly :=
  Program.activeDerivative (polyOperations bases width) d.toData

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
