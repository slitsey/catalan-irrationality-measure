module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Certificates
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Check
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteFactory
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box SolveAux SolveAux.Period
open CatalanCore.Uniform.Decay.CurveSign

inductive PeriodRegion where
  | wide | left | right

namespace RowPeriod

def coordinateExpressions (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension) :
    Fin r.format.dimension → Scalar (r.period.n+1) :=
  fun j => r.period.coordinates (Fin.cast hd.symm j)

def sourceLo (c : PeriodCertificate) : PeriodRegion → Fin (c.n+1) → ℚ
  | .wide => Fin.cons c.algebra.tlo c.algebra.wide.lo
  | .left => Fin.cons c.algebra.tlo c.algebra.left.lo
  | .right => Fin.cons c.algebra.thi c.algebra.right.lo

def sourceHi (c : PeriodCertificate) : PeriodRegion → Fin (c.n+1) → ℚ
  | .wide => Fin.cons c.algebra.thi c.algebra.wide.hi
  | .left => Fin.cons c.algebra.tlo c.algebra.left.hi
  | .right => Fin.cons c.algebra.thi c.algebra.right.hi

def imageLo (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension) (region : PeriodRegion) :
    Fin r.format.dimension → ℚ :=
  fun j => ((coordinateExpressions r hd j).enclosure (sourceLo r.period region) (sourceHi r.period region)).value.lo

def imageHi (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension) (region : PeriodRegion) :
    Fin r.format.dimension → ℚ :=
  fun j => ((coordinateExpressions r hd j).enclosure (sourceLo r.period region) (sourceHi r.period region)).value.hi

/-- Each sharp endpoint has a cache certified on exactly its own image box. -/
def endpointRow (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension) (right : Bool) : CertifiedRowData :=
  { r with kernelCache := if right then r.period.rightCache else r.period.leftCache
           lo := imageLo r hd (if right then .right else .left)
           hi := imageHi r hd (if right then .right else .left) }

def coordinateCheck (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension) : Bool :=
  decide (∀ j,r.lo j≤ imageLo r hd .wide j ∧ imageHi r hd .wide j≤ r.hi j)

def balls (bits : ℕ) (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension)
    (region : PeriodRegion) (p : PieceCertificate) : Ball×Ball×Ball :=
  let kds := finiteLeafBalls bits r.format.geometry (.reW r.format.values.J)
    (imageLo r hd region) (imageHi r hd region) p.a p.h
  (kds.2.1,kds.2.2,kds.1)

def residualPieces (factory : PieceCertificate → Ball×Ball×Ball) : ℚ → List PieceCertificate → Bool
  | cursor,[] => decide (cursor=1)
  | cursor,p::ps => decide (p.a=cursor ∧ 0<p.h) &&
      residualCheck p.v (factory p).1 (factory p).2.1 p.delta && residualPieces factory (cursor+p.h) ps

abbrev IntegralTest := (r : CertifiedRowData) → (Fin r.format.dimension → ℚ) →
  (Fin r.format.dimension → ℚ) → IntegralCertificate → RatInterval → Bool
abbrev ResidualTest := (r : CertifiedRowData) → (Fin r.format.dimension → ℚ) →
  (Fin r.format.dimension → ℚ) → IntegralCertificate → Bool

/-- Geometry, junction and coordinate boxes come from the actual row.
The packed numerical tests are installed once, outside all row data. -/
def check (cacheCheck : CertifiedRowData → Bool) (integralTest : IntegralTest) (residualTest : ResidualTest)
    (r : CertifiedRowData) : Bool :=
  if hd : r.period.dimension=r.format.dimension then
    let coordinates := coordinateExpressions r hd
    let required := r.format.geometry.characteristicRows.map (substitute coordinates)
    coordinateCheck r hd &&
      Signs.expressionCoverCheck required (List.ofFn r.period.equations) &&
      r.period.algebra.check r.period.equations &&
      r.format.algebraCheck (imageLo r hd .wide) (imageHi r hd .wide) &&
      finiteLeafCheck r.format.geometry (.reW r.format.values.J) (imageLo r hd .wide) (imageHi r hd .wide) &&
      cacheCheck (endpointRow r hd false) && cacheCheck (endpointRow r hd true) &&
      integralTest (endpointRow r hd false) (imageLo r hd .left) (imageHi r hd .left)
        r.period.leftIntegral r.period.algebra.leftValue &&
      integralTest (endpointRow r hd true) (imageLo r hd .right) (imageHi r hd .right)
        r.period.rightIntegral r.period.algebra.rightValue &&
      residualTest r (imageLo r hd .wide) (imageHi r hd .wide) r.period.familyIntegral
  else false

end RowPeriod
end CatalanCore.Uniform.Decay.Machine.Direct
