module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightTermRelation
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarProgram
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Cubic
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem scalar_cubicDerivative_path (bases : Powers) (ha : bases.a=2) (hb : bases.b=5) (w : ℂ) (s : ℝ) :
    Program.cubicDerivative (scalarOperations bases ((s-1/2:ℝ):ℂ)) w=Loop.cubicDerivative w s := by
  norm_num [Program.cubicDerivative,scalarOperations,Operations.integer,Operations.pow,Powers.value,
    ha,hb,GaussianInt.toComplex_def',Loop.cubicDerivative]
  push_cast
  ring

theorem scalar_heightTerms (bases : Powers) (ha : bases.a=2) (hb : bases.b=5)
    (n : ℕ) (w yw u0 u1 u3 q0 q1 dq0 dq1 : ℂ) (s : ℝ) :
    heightTerms (scalarOperations bases ((s-1/2:ℝ):ℂ)) n w yw u0 u1 u3 q0 q1 dq0 dq1=
      [(n:ℂ)*(u0-u3)*Loop.cubicDerivative w s+2*q0+((s-1/2:ℝ):ℂ)*dq0,
       (n:ℂ)*(u1-yw-((s-1/2:ℝ):ℂ)*u3)*Loop.cubicDerivative w s+dq1] := by
  unfold heightTerms
  rw [scalar_cubicDerivative_path bases ha hb]
  norm_num [scalarOperations,Operations.integer,Powers.value,GaussianInt.toComplex_def']
  repeat' constructor <;> ring

#print axioms scalar_heightTerms
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
