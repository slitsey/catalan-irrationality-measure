module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.LeftZeroData
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineFamilyData
public import CatalanCore.Uniform.Root.G239.Curve.NodeListData

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
open RateIntegrals

/-- Three affine candidate comparisons at either fixed parameter endpoint; no residual table. -/
def candidateCheck (scale delta : ℤ) (centre slopes coords : List ℤ) (direction : ℤ)
    (denominator : ℕ) : Bool :=
  decide (0 < scale ∧ 0 < denominator ∧ centre.length ≥ 4 ∧ slopes.length ≥ 3 ∧ coords.length ≥ 4) &&
  (List.range 3).all (fun i => decide
    (Int.natAbs (coords.getD (i+1) 0*scale-centre.getD (i+1) 0*scale-
      direction*slopes.getD i 0*delta)*denominator ≤ (scale*scale).toNat))

end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
