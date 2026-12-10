module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.CorrectedPhysical
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.Reference
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.Corrected
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem scalar_corrected_mode_evaluation {P : Parameters} (d : AlgebraicData P) (bases : Powers)
    (ha : bases.a=2) (hnode : AlgebraicData.OrdinaryLocalNode d.infinityPolynomial (-(AlgebraicData.beta P : ℂ)) 0)
    (x z V : ℂ) (hz : z ≠ 0) (hm : z-1 ≠ 0) (hi : z+Complex.I ≠ 0) :
    Program.horner (scalarOperations bases x) V
      ((corrected (scalarOperations bases x) (algebraicNormalized P)
        (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
          (d.v 0) (d.v 1) (d.v 2) (d.v 3))).map (fun row => (hornerPolynomial row).eval z))=
      (z+Complex.I)^8*d.G (chartModeReference P 3 z+V/(z+Complex.I)^2) z := by
  rw [chartModeReference,if_pos rfl]
  apply scalar_corrected_physical_evaluation d bases ha x z V hz hm hi
  intro j
  let o := scalarOperations bases x
  let cs := Program.sourceCoefficients o (algebraicNormalized P) (d.v 0) (d.v 1) (d.v 2) (d.v 3)
  let B := Program.multiplyLists o [o.integer 0,o.integer 1] [o.integer (-1),o.integer 1]
  change (hornerPolynomial (ChartTruncation.rawCorrectedRow o (algebraicNormalized P) cs j)).eval z=
    ((hornerPolynomial B).eval z)^4*(hornerPolynomial ((corrected o (algebraicNormalized P) cs).getD j [])).eval z
  have hB : (hornerPolynomial B).eval z=z*(z-1) := (scalar_corrected_inputs bases x z (algebraicNormalized P)).1
  have hp := (ChartTruncation.scalar_corrected_semantics d bases ha x hnode j j.isLt).1
  have he := congrArg (fun p : ℂ[X] => p.eval z) hp
  change (hornerPolynomial (ChartTruncation.rawCorrectedRow o (algebraicNormalized P) cs j)).eval z=
    _ at he
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X] at he
  rw [he,hB]
  ring

#print axioms scalar_corrected_mode_evaluation
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source