module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.ScalarSound
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.HalfEnclosures
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.ScalarCheck
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Z3Checks
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing.Arithmetic
open Complex RateIntegrals
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open PeriodSigns.Arithmetic.Unit

theorem zero_input_valid : RateIntegrals.Arithmetic.Z3.approximation.valid=true := by
  have getValid (n bases width scale d v k anchor height power approximation inverse bounds)
      (h : RateIntegrals.Arithmetic.unitCheck n bases width scale d v k anchor height power approximation inverse bounds=true) :
      approximation.valid=true := by
    simp only [RateIntegrals.Arithmetic.unitCheck,Bool.and_eq_true] at h
    tauto
  exact getValid _ _ _ _ _ _ _ _ _ _ _ _ _ RateIntegrals.Arithmetic.Z3.checked

theorem midpointFraction_value (p : Kernel.Poly) (hp : p.valid=true) (hb : p.bits=0) :
    (midpointFraction p).value=seedFunction p (1/2) := by
  simpa only [midpointFraction,GaussianFraction.value,Nat.cast_mul,Nat.cast_ofNat,seedFunction,G239.inputFunction,show G239.unitScale=unitScale from rfl] using (midpoint_value p hp hb).symm

theorem scalar_centres_value : scalarMiddleCentres.1.value=zeroMiddleCentre ∧
    scalarMiddleCentres.2.value=halfMiddleCentre 3 := by
  have hz := midpointFraction_value _ zero_input_valid rfl
  have h0 := midpointFraction_value _ G239.half_inputs_valid.1 rfl
  have h1 := midpointFraction_value _ G239.half_inputs_valid.2.1 rfl
  have h2 := midpointFraction_value _ G239.half_inputs_valid.2.2 rfl
  simp only [midpointFraction,GaussianFraction.value] at hz h0 h1 h2
  have hsR : (unitScale:ℝ)≠0 := by norm_num [unitScale]
  constructor
  all_goals
    simp only [zeroMiddleCentre,zeroPhysical,zeroApprox,halfMiddleCentre,halfPhysical,halfApprox,
      halfReference,rootSum,zeroReference,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
      Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.isValue,show (3:ℕ)<3 ↔ False by decide,
      ↓reduceDIte,↓reduceIte]
    norm_num
    simp only [← hz,← h0,← h1,← h2]
    norm_num [scalarMiddleCentres,GaussianFraction.value,GaussianFraction.add,GaussianFraction.sub,
      GaussianFraction.neg,GaussianFraction.mul,GaussianFraction.div,GaussianFraction.inv,
      scalarOne,scalarI,scalarTwo,scalarQuarter,scalarSixteenth,scalarZeroPoint,scalarHalfPoint,
      constantFraction,unitNormalized,Poly.constant,Powers.value,unitBases,
      midpointFraction,KernelPoint.complexPair,infinityPath,AlgebraicData.a1,AlgebraicData.a2,
      AlgebraicData.a3,AlgebraicData.b1,AlgebraicData.b2,AlgebraicData.beta,CatalanCore.GNV.g239]
    apply Complex.ext <;> simp [Complex.div_re,Complex.div_im,Complex.normSq_apply] <;> field_simp [hsR] <;> ring

#print axioms scalar_centres_value
end CatalanCore.Uniform.Root.G239.Curve.NodePairing.Arithmetic
