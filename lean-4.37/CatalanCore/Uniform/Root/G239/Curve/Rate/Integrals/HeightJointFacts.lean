module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightCheck
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightQuadraticMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.JoinedHalfArithmetic
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

def heightZeroResult : QuadraticRootResult := quadraticRootPrepare unitBases 2048 unitScale 32
  heightTransformedJets heightZeroInput 1000000 10000000000

def heightTwoResult : QuadraticRootResult := quadraticRootPrepare unitBases 2048 unitScale 32
  heightRegularJets heightTwoInput 1000000 10000000000

def heightThreeResult : QuadraticRootResult := quadraticRootPrepare unitBases 2048 unitScale 32
  heightTransformedJets heightThreeInput 1000000 10000000000

def heightDerivativeJet : Jet := quadraticDerivative (sharpOperations 8 unitBases 2048 unitScale 32)
  (Jet.constant 8 unitBases unitScale (Poly.constant (-2,0)))
  (Jet.constant 8 unitBases unitScale (Poly.constant (1,0) ⟨1,0,0,0⟩)) heightParameterJets.w

def heightLeftJet : Jet :=
  let o := sharpOperations 8 unitBases 2048 unitScale 32
  o.mul (o.add (o.add heightParameterJets.yw (o.mul o.coordinate heightZeroResult.corrected))
    (o.neg heightTwoResult.corrected)) heightDerivativeJet

def heightRightJet : Jet :=
  let o := sharpOperations 8 unitBases 2048 unitScale 32
  o.mul (o.add (o.add heightParameterJets.yw (o.mul o.coordinate heightThreeResult.corrected))
    (o.neg heightTwoResult.corrected)) heightDerivativeJet

def heightRootError : ℕ := upperQuotient (5*jetTotalBound heightDerivativeJet) (4*10000000000)

def heightIntegerBound : ℤ := joinedHalfUpper unitBases 2048 unitScale heightLeftJet heightRightJet+
  (heightRootError : ℤ)

theorem height_joint_facts : heightZeroResult.checked=true ∧ heightTwoResult.checked=true ∧
    heightThreeResult.checked=true ∧ heightLeftJet.fineCheck 2048=true ∧
    heightRightJet.fineCheck 2048=true ∧
    (232 : ℤ)*heightIntegerBound*250<265483*(unitScale : ℤ) := by
  unfold heightZeroResult heightTwoResult heightThreeResult heightLeftJet heightRightJet
    heightIntegerBound heightRootError joinedHalfUpper heightDerivativeJet
    heightTransformedJets heightRegularJets heightSourceJets
  have hh := heightJoint_checked
  unfold heightJointCheck quadraticHeightCheck at hh
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  refine ⟨hh.1.1.1.1.1,hh.1.1.1.1.2,hh.1.1.1.2,hh.1.1.2,hh.1.2,?_⟩
  simpa only [heightZeroResult,heightTwoResult,heightThreeResult,heightLeftJet,heightRightJet,
    heightIntegerBound,heightRootError,joinedHalfUpper,heightDerivativeJet,
    heightTransformedJets,heightRegularJets,heightSourceJets,Nat.cast_ofNat] using hh.2.2.2.2

#print axioms height_joint_facts
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
