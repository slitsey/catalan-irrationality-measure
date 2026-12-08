module

public import CatalanCore.Uniform.Decay.Class.CurveSignSignedRealTrace
public import CatalanCore.Uniform.Decay.Class.CurveSignInteriorZeroPlan
public import CatalanCore.Uniform.Decay.Class.CurveSignPairingSectors
public import CatalanCore.Uniform.Decay.Class.CurveSignPairingSimpleGraph

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open CatalanCore.Uniform.Decay.CurveSign

abbrev ParameterVector (n : ℕ) := Fin n → ℝ

structure ParameterSpec (n : ℕ) where
  bounds : Fin n → RatInterval
  identities : List (SturmScalarExpr n)

def ParameterSpec.Holds {n : ℕ} (spec : ParameterSpec n) (θ : ParameterVector n) : Prop :=
  (∀ i, (spec.bounds i).Contains (θ i)) ∧
    ∀ equation ∈ spec.identities, sturmScalarValue θ equation = 0

/-- The frozen arithmetic checkers remain the producers of real root
isolations. The row keeps which proof method applies to its polynomial. -/
inductive RootCheckRow (n : ℕ) where
  | sturm {k : ℕ} {p : SturmPolynomialExpr n} {tail : List (SturmPolynomialExpr n)}
      (chain : SturmChainReceipt n p tail) (seed : SturmScaledRemainderReceipt n)
      (count : RealSturmCountReceipt k)
  | degree (p : SturmPolynomialExpr n) {k : ℕ} (certificate : RealRootDegreeCert k)
  | factor (p : SturmPolynomialExpr n) {k : ℕ} (certificate : RealRootFactorCert k)

def RootCheckRow.check {n : ℕ} : RootCheckRow n → Bool
  | .sturm chain seed count => realSparseSturmCheck chain seed count
  | .degree _ certificate => realRootDegreeCheck certificate
  | .factor _ certificate => realRootFactorCheck certificate

structure CandidateCheckRow (n : ℕ) where
  auxiliaries : ℕ
  system : CandidateSystem n auxiliaries
  certificate : CandidateIdentityCert system

def CandidateCheckRow.check {n : ℕ} (row : CandidateCheckRow n) : Bool :=
  candidateCheck row.system row.certificate

structure CurveSignData (n : ℕ) where
  parameters : ParameterSpec n
  realRoots : Array (RootCheckRow n)
  candidates : Array (CandidateCheckRow n)
  realTrace : RealTracePlan
  interiorZeros : InteriorZeroPlan
  boundaryValues : BoundaryValueData
  localOrders : LocalOrderData
  pairing : PairingData
  cutCount : ℕ

def checkCurveSign {n : ℕ} (d : CurveSignData n) : Bool :=
  d.realRoots.all RootCheckRow.check &&
  d.candidates.all CandidateCheckRow.check &&
  checkBoundaryValues d.boundaryValues &&
  checkLocalOrders d.boundaryValues d.localOrders &&
  checkPairing d.localOrders d.boundaryValues d.pairing &&
  (pairingPlan d.pairing).checkSimpleEdges

end CatalanCore.Uniform.Decay.Class.CurveSign
