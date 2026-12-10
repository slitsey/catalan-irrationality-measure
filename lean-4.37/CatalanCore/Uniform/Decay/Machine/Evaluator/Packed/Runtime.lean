module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Compile
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Lower

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

/-- An integer numerator circuit with an explicit common denominator. -/
structure ScaledCircuit where
  numerator : Circuit
  scale : ℕ

noncomputable def ScaledCircuit.value (a : ScaledCircuit) (z : ℂ) : ℂ :=
  a.numerator.evaluate GaussianInt.toComplex z / (a.scale : ℂ)

def ScaledCircuit.multiply (a b : ScaledCircuit) : ScaledCircuit :=
  ⟨.multiply a.numerator b.numerator, a.scale*b.scale⟩

def ScaledCircuit.negate (a : ScaledCircuit) : ScaledCircuit :=
  ⟨.multiply (.constant (-1)) a.numerator, a.scale⟩

def ScaledCircuit.add (a b : ScaledCircuit) : ScaledCircuit :=
  if a.scale=b.scale then ⟨.add a.numerator b.numerator,a.scale⟩ else
    let D := Nat.lcm a.scale b.scale
    ⟨.add (.multiply (.constant ((D/a.scale : ℕ) : GaussianInt)) a.numerator)
      (.multiply (.constant ((D/b.scale : ℕ) : GaussianInt)) b.numerator), D⟩

def ScaledCircuit.subtract (a b : ScaledCircuit) : ScaledCircuit := a.add b.negate

def ScaledCircuit.upper (a : ScaledCircuit) : ℚ := (circuitMass a.numerator : ℚ)/(a.scale : ℚ)
def ScaledCircuit.coarseUpper (a : ScaledCircuit) : ℚ := (a.numerator.cap : ℚ)/(a.scale : ℚ)
def ScaledCircuit.lower (a : ScaledCircuit) : ℚ := (circuitLower a.numerator : ℚ)/(a.scale : ℚ)

def preparedCircuit (p : PreparedPolynomial) (t y : Circuit) (td yd : ℕ) : ScaledCircuit :=
  ⟨compileNumerator p t y td yd, compiledDenominator p td yd⟩

def inputCircuit (B : ℕ) (cs : List (ℤ × ℤ)) : ScaledCircuit :=
  ⟨coefficientCircuit cs, 2^B⟩

def parameterNumerator (t₀ h : ℚ) : Circuit :=
  let D := Nat.lcm t₀.den h.den
  .add (.constant ((t₀.num*(D/t₀.den) : ℤ) : GaussianInt))
    (.multiply (.constant ((h.num*(D/h.den) : ℤ) : GaussianInt)) .indeterminate)

def parameterDenominator (t₀ h : ℚ) : ℕ := Nat.lcm t₀.den h.den

structure PieceBounds where
  W : ℚ
  WG : ℚ
  residual : ℚ
  error : ℚ
  denominator : ℚ

/-- Exact packed polynomial arithmetic on a whole piece, followed by coefficient
l1 readout. Rational divisions occur only in the five returned scalar bounds. -/
def boundsProgram {n : ℕ} (d : PreparedIntegral n) (t₀ h : ℚ) (B : ℕ)
    (Y G : List (ℤ × ℤ)) (q : ℤ × ℤ) : Option PieceBounds :=
  let t := parameterNumerator t₀ h
  let td := parameterDenominator t₀ h
  let y := inputCircuit B Y
  let g := inputCircuit B G
  let q' : ScaledCircuit := ⟨.constant ⟨q.1,q.2⟩,2^B⟩
  let r := preparedCircuit d.residual t y.numerator td y.scale
  let s := preparedCircuit d.derivative t y.numerator td y.scale
  let nn := preparedCircuit d.numerator t y.numerator td y.scale
  let dn := preparedCircuit d.denominator t y.numerator td y.scale
  let k := (ScaledCircuit.mk (.constant 1) 1).subtract (q'.multiply s)
  let e := nn.subtract (g.multiply dn)
  if k.upper < 1/16 then
    some ⟨y.coarseUpper,g.coarseUpper,r.upper,e.upper,dn.lower⟩
  else none

end CatalanCore.Uniform.Decay.Machine.Fast.Packing

