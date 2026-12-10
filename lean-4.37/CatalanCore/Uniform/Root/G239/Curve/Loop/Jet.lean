module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.CompactNorm
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Program

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

/-- A first-order parameter expansion with a scalar bound for all higher-order terms. -/
structure Jet where
  centre : Poly
  first : List Poly
  bounds : Bounds

def Jet.constant (n : ℕ) (bases : Powers) (scale : ℕ) (p : Poly) : Jet :=
  ⟨p,List.replicate n (Poly.constant (0,0)),⟨p.normUpper bases scale,0,0⟩⟩

def Jet.variable (n : ℕ) (bases : Powers) (scale : ℕ) (p radius : Poly) (j : ℕ) : Jet :=
  ⟨p,(List.range n).map (fun i => if i=j then radius else Poly.constant (0,0)),
    ⟨p.normUpper bases scale,radius.normUpper bases scale,0⟩⟩

def Jet.add (bases : Powers) (width : ℕ) (p q : Jet) : Jet :=
  ⟨p.centre.add bases width q.centre,
    List.zipWith (Poly.add bases width) p.first q.first,p.bounds.add q.bounds⟩

def Jet.neg (p : Jet) : Jet :=
  ⟨p.centre.neg,p.first.map Poly.neg,p.bounds⟩

def Jet.mul (bases : Powers) (width scale : ℕ) (p q : Jet) : Jet :=
  ⟨p.centre.mul q.centre,
    List.zipWith (fun a b => (p.centre.mul b).add bases width (a.mul q.centre)) p.first q.first,
    p.bounds.mul scale q.bounds⟩

/-- Normalization reads each source norm once inside the kernel; nothing is stored as a result literal. -/
def Jet.normalize (bases : Powers) (width scale : ℕ) (p : Jet) : Jet :=
  if p.centre.stateCheck width && p.first.all (Poly.stateCheck width) then
    ⟨p.centre,p.first,⟨p.centre.massUpper bases width scale,
      (p.first.map (Poly.massUpper bases width scale)).sum,p.bounds.remainder⟩⟩
  else p

def Jet.operations (n : ℕ) (bases : Powers) (width scale : ℕ) : Operations Jet where
  constant := fun z den => Jet.constant n bases scale (Poly.constant z den)
  add := Jet.add bases width
  neg := Jet.neg
  mul := Jet.mul bases width scale
  coordinate := Jet.constant n bases scale (Poly.halfCoordinate width)
  normalize := Jet.normalize bases width scale

def Jet.fineCheck (width : ℕ) (p : Jet) : Bool :=
  p.centre.stateCheck width && p.first.all (Poly.stateCheck width)

def Jet.fineBound (bases : Powers) (width scale : ℕ) (p : Jet) : ℕ :=
  p.centre.massUpper bases width scale+
    (p.first.map (Poly.massUpper bases width scale)).sum+p.bounds.remainder

def Jet.coarseCheck (width : ℕ) (p : Jet) : Bool := p.centre.stateCheck width

def Jet.coarseBound (bases : Powers) (width scale : ℕ) (p : Jet) : ℕ :=
  p.centre.massUpper bases width scale+p.bounds.linear+p.bounds.remainder

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
