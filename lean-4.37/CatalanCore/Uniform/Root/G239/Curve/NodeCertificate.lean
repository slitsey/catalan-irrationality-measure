module

public import CatalanCore.Uniform.Root.G239.Curve.NodeListChecks
public import CatalanCore.Uniform.Root.G239.Curve.NodePolynomialBindings
public import CatalanCore.Uniform.Root.G239.Curve.DensePolynomial
public import CatalanCore.Uniform.Root.G239.Curve.PolynomialSection
public import CatalanCore.Uniform.Root.G239.Curve.IntegerInterval

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open CatalanCore.Uniform.Decay.CurveSign

def nodeParameterMiddle : ℚ := ((nodeListCentre[0]! : ℤ) : ℚ)/(nodeListScale : ℚ)
def nodeParameterLo : ℚ := ((nodeListCentre[0]!-nodeListDelta : ℤ) : ℚ)/(nodeListScale : ℚ)
def nodeParameterHi : ℚ := ((nodeListCentre[0]!+nodeListDelta : ℤ) : ℚ)/(nodeListScale : ℚ)

def nodeIntegerPolynomials (i : Fin 9) : IntegerPolynomial.Poly 10 :=
  ListPolynomial.toPolynomial 10 nodeRawEquations[i.val]!

noncomputable def nodeAlgebraicValue (t : ℝ) (x : Fin 9 → ℝ) : Fin 9 → ℝ :=
  IntegerPolynomial.sectionValue nodeIntegerPolynomials t x

noncomputable def nodeAlgebraicDerivative (t : ℝ) (x : Fin 9 → ℝ) :
    (Fin 9 → ℝ) →L[ℝ] (Fin 9 → ℝ) :=
  IntegerPolynomial.sectionDerivative nodeIntegerPolynomials t x

def nodeIntegerCertificate : KrawczykCert 9 where
  centre := fun i => ((nodeListCentre[i.val+1]! : ℤ) : ℚ)/(nodeListScale : ℚ)
  radius := fun _ => (5 : ℚ)*(nodeListDelta : ℚ)/(nodeListScale : ℚ)
  preconditioner := Matrix.of (fun i j =>
    (((nodeListPreconditioner[i.val]!)[j.val]! : ℤ) : ℚ)/(nodeListScale : ℚ))
  leftInverse := Matrix.of (fun i j => (nodeListScale : ℚ)*
    (((nodeListInverseNumerator[i.val]!)[j.val]! : ℤ) : ℚ)/(nodeListInverseDenominator : ℚ))
  residual := fun i => IntegerSystem.liftBounds nodeListBounds[i.val]! nodeListScale
  jacobian := fun i j => IntegerSystem.liftBounds
    ((nodeListJacobianColumns[j.val]!)[i.val]!) nodeListScale
  contraction := 1/10

def nodeIntegerDefect (i : Fin 9) : RatInterval :=
  let a := nodeListPreconditioner[i.val]!
  let f := IntegerSystem.magnitude (IntegerSystem.intervalDot a (nodeListBounds.take 9))
  let slope := IntegerSystem.magnitude (IntegerSystem.intervalDot a nodeListParameter)
  let upper := (((f : ℤ)*nodeListScale+(slope : ℤ)*nodeListDelta : ℤ) : ℚ)/(nodeListScale : ℚ)^3
  ⟨-upper,upper⟩

theorem nodeAlgebraicValue_continuous :
    Continuous (fun p : ℝ × (Fin 9 → ℝ) => nodeAlgebraicValue p.1 p.2) :=
  IntegerPolynomial.section_continuous nodeIntegerPolynomials

theorem nodeAlgebraic_hasFDerivAt (t : ℝ) (x : Fin 9 → ℝ) :
    HasFDerivAt (nodeAlgebraicValue t) (nodeAlgebraicDerivative t x) x :=
  IntegerPolynomial.section_hasFDerivAt nodeIntegerPolynomials t x

end CatalanCore.Uniform.Root.G239.Curve
