module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Certificates
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Readout
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.CurveSign

abbrev RowFactorList := List (CoefficientData × ℚ)
/-- Payload order is K factors, D factors, S factors. -/
abbrev RowFactorTriple := RowFactorList × RowFactorList × RowFactorList

def leafImaginary {n : ℕ} : ValueLeaf n → Bool
  | .imW _ | .imPhaseInf => true
  | _ => false

def leafNegate {n : ℕ} : ValueLeaf n → Bool
  | .L => true
  | _ => false

def integralBoxCheck {n : ℕ} (c : IntegralCertificate) (lo hi : Fin n → ℚ) : Bool :=
  decide (c.parameterLo.length=n ∧ c.parameterHi.length=n) &&
    (List.finRange n).all (fun i => decide (c.parameterLo.getD i.val 0 ≤ lo i ∧ hi i ≤ c.parameterHi.getD i.val 0))

/-- The arithmetic provider consumes short factor lists, compactly spreads
and multiplies packed integer pairs, and computes mass only at the end.
No Ball.mul or Circuit execution occurs in this adapter. -/
def rowValueCheck
    (factorLists : (g : GeometryFormat) → ValueLeaf g.unknownCount →
      (Fin g.unknownCount → ℚ) → (Fin g.unknownCount → ℚ) → PieceCertificate → RowFactorTriple)
    (selectionCheck : (g : GeometryFormat) → ValueLeaf g.unknownCount →
      (Fin g.unknownCount → ℚ) → (Fin g.unknownCount → ℚ) → Bool)
    (numericCheck : IntegralCertificate → (PieceCertificate → RowFactorTriple) →
      Bool → Bool → RatInterval → Bool)
    (r : CertifiedRowData) (j : Fin r.format.values.leaves.length) : Bool :=
  let leaf := r.format.values.leaves.get j
  let certificate := r.integrals j
  integralBoxCheck certificate r.lo r.hi &&
    selectionCheck r.format.geometry leaf r.lo r.hi &&
    numericCheck certificate (factorLists r.format.geometry leaf r.lo r.hi)
      (leafImaginary leaf) (leafNegate leaf) (r.intervals j)

end CatalanCore.Uniform.Decay.Machine.Direct
