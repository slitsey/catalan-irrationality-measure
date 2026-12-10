module
public import CatalanCore.Uniform.Root.G239.Curve.RankBallRepData
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 20000
namespace CatalanCore.Uniform.Root.G239.Curve.RankAnchors
open RankExpression CatalanCore.Uniform.Decay.Machine.Eval
theorem checked0_0 : ballEval scale input0 (coefficientExpr 0)=some (coefficient0 0) := by decide +kernel
theorem checked0_1 : ballEval scale input0 (coefficientExpr 1)=some (coefficient0 1) := by decide +kernel
theorem checked0_2 : ballEval scale input0 (coefficientExpr 2)=some (coefficient0 2) := by decide +kernel
theorem checked0_3 : ballEval scale input0 (coefficientExpr 3)=some (coefficient0 3) := by decide +kernel
theorem checked0_4 : ballEval scale coefficient0 dExpr=some (sturm0 2) := by decide +kernel
theorem checked0_5 : ballEval scale coefficient0 eExpr=some (sturm0 3) := by decide +kernel
theorem checked0_6 : ballEval scale sturm0 qExpr=some rankQ0 := by decide +kernel
theorem checked0_7 : (ballEval scale sturm0 sExpr).map FBall.neg=some rankS0 := by decide +kernel
theorem checked0_8 : 0<rankQ0.re-(rankQ0.rad : ℤ) ∧ 0<rankS0.re-(rankS0.rad : ℤ) := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve.RankAnchors
