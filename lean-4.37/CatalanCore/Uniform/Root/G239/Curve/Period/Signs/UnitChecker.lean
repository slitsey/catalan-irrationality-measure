module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.QuarticSource
public import CatalanCore.Uniform.Root.G239.Curve.Loop.CompactNorm

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

structure PathCoefficients where
  midpoint : Poly
  slope : Poly
  bulge : Poly

structure RootValues where
  residual : Poly
  inverseDefect : Poly
  quadratic : Poly
  cubic : Poly
  quartic : Poly

structure Thresholds where
  residual : ℕ × ℕ
  inverseDefect : ℕ × ℕ
  quadratic : ℕ × ℕ
  cubic : ℕ × ℕ
  quartic : ℕ × ℕ

/-- A quadratic path, followed by the shared physical quartic program.
Inputs alone are stored; all products and coefficient masses are computed. -/
def rootValues (bases : Powers) (width : ℕ) (d : Normalized) (coords : List ℤ)
    (path : PathCoefficients) (approximation inverse : Kernel.Poly) : RootValues :=
  let o := polyOperations bases width
  let X := o.mul (o.integer 2) o.coordinate
  let z := o.add path.midpoint (o.add (o.mul path.slope X)
    (o.mul path.bulge (o.add (o.integer 1) (o.neg (o.pow X 2)))))
  let v := fun j => Poly.constant (coords.getD j 0,0) ⟨0,0,0,1⟩
  let source := Program.sourceCoefficients o d.toData (v 0) (v 1) (v 2) (v 3)
  let cs := source.map (fun row => Program.horner o z row)
  let U := Poly.input width approximation ⟨1,0,0,1⟩
  let J := Poly.input width inverse ⟨1,0,0,1⟩
  let shifted := Program.shiftedQuartic o cs U
  let zero := o.integer 0
  ⟨o.mul J (shifted.getD 0 zero),
    o.add (o.integer 1) (o.neg (o.mul J (shifted.getD 1 zero))),
    o.mul J (shifted.getD 2 zero),o.mul J (shifted.getD 3 zero),
    o.mul J (shifted.getD 4 zero)⟩

def massCheck (bases : Powers) (width : ℕ) (p : Poly) (bound : ℕ × ℕ) : Bool :=
  p.boundCheck bases width p.readDepth bound.1 bound.2

def unitCheck (bases : Powers) (width : ℕ) (d : Normalized) (coords : List ℤ)
    (path : PathCoefficients) (approximation inverse : Kernel.Poly) (bounds : Thresholds) : Bool :=
  let values := rootValues bases width d coords path approximation inverse
  approximation.valid && inverse.valid &&
    massCheck bases width values.residual bounds.residual &&
    massCheck bases width values.inverseDefect bounds.inverseDefect &&
    massCheck bases width values.quadratic bounds.quadratic &&
    massCheck bases width values.cubic bounds.cubic &&
    massCheck bases width values.quartic bounds.quartic

theorem unitCheck_spec (bases : Powers) (width : ℕ) (d : Normalized) (coords : List ℤ)
    (path : PathCoefficients) (approximation inverse : Kernel.Poly) (bounds : Thresholds)
    (h : unitCheck bases width d coords path approximation inverse bounds = true) :
    approximation.valid = true ∧ inverse.valid = true ∧
    massCheck bases width (rootValues bases width d coords path approximation inverse).residual bounds.residual = true ∧
    massCheck bases width (rootValues bases width d coords path approximation inverse).inverseDefect bounds.inverseDefect = true ∧
    massCheck bases width (rootValues bases width d coords path approximation inverse).quadratic bounds.quadratic = true ∧
    massCheck bases width (rootValues bases width d coords path approximation inverse).cubic bounds.cubic = true ∧
    massCheck bases width (rootValues bases width d coords path approximation inverse).quartic bounds.quartic = true := by
  simpa only [unitCheck,Bool.and_eq_true,and_assoc] using h

end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
