module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarProgram

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial
open CatalanCore.Uniform.Root.G239.Curve
open CatalanMeasure.Parametric

theorem scalar_source_G {P : Parameters} (d : AlgebraicData P) (bases : Powers)
    (ha : bases.a=2) (x t y : ℂ) :
    Program.horner (scalarOperations bases x) y
      ((Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
        (d.v 0) (d.v 1) (d.v 2) (d.v 3)).map (Program.horner (scalarOperations bases x) t))=
      d.G y t := by
  simp only [Program.sourceCoefficients,Program.addLists,Program.multiplyLists,Program.scaleList,
    List.map_cons,List.map_nil,Program.horner,scalarOperations,Operations.integer,Operations.pow,
    algebraicNormalized,Powers.value,ha,GaussianInt.toComplex_def']
  simp only [AlgebraicData.G,AlgebraicData.GPolynomial,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,
    AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,AlgebraicData.A1,AlgebraicData.B1,
    AlgebraicData.C0,AlgebraicData.C2,AlgebraicData.A0,AlgebraicData.A3,AlgebraicData.B0,
    AlgebraicData.B4,AlgebraicData.beta]
  norm_num
  push_cast
  ring

#print axioms scalar_source_G
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
