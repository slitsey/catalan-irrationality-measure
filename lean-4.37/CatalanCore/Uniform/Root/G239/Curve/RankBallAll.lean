module
public import CatalanCore.Uniform.Root.G239.Curve.RankBallData
public import CatalanCore.Uniform.Root.G239.Curve.RankBallRepresentative
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 20000
namespace CatalanCore.Uniform.Root.G239.Curve.RankAnchors
open RankExpression CatalanCore.Uniform.Decay.Machine.Eval
theorem checked1_0 : ballEval scale input1 (coefficientExpr 0)=some (coefficient1 0) := by decide +kernel
theorem checked1_1 : ballEval scale input1 (coefficientExpr 1)=some (coefficient1 1) := by decide +kernel
theorem checked1_2 : ballEval scale input1 (coefficientExpr 2)=some (coefficient1 2) := by decide +kernel
theorem checked1_3 : ballEval scale input1 (coefficientExpr 3)=some (coefficient1 3) := by decide +kernel
theorem checked1_4 : ballEval scale coefficient1 dExpr=some (sturm1 2) := by decide +kernel
theorem checked1_5 : ballEval scale coefficient1 eExpr=some (sturm1 3) := by decide +kernel
theorem checked1_6 : ballEval scale sturm1 qExpr=some rankQ1 := by decide +kernel
theorem checked1_7 : ballEval scale sturm1 sExpr=some rankS1 := by decide +kernel
theorem checked1_8 : 0<rankQ1.re-(rankQ1.rad : ℤ) ∧ 0<rankS1.re-(rankS1.rad : ℤ) := by decide +kernel
theorem checked2_0 : ballEval scale input2 (coefficientExpr 0)=some (coefficient2 0) := by decide +kernel
theorem checked2_1 : ballEval scale input2 (coefficientExpr 1)=some (coefficient2 1) := by decide +kernel
theorem checked2_2 : ballEval scale input2 (coefficientExpr 2)=some (coefficient2 2) := by decide +kernel
theorem checked2_3 : ballEval scale input2 (coefficientExpr 3)=some (coefficient2 3) := by decide +kernel
theorem checked2_4 : ballEval scale coefficient2 dExpr=some (sturm2 2) := by decide +kernel
theorem checked2_5 : ballEval scale coefficient2 eExpr=some (sturm2 3) := by decide +kernel
theorem checked2_6 : ballEval scale sturm2 qExpr=some rankQ2 := by decide +kernel
theorem checked2_7 : ballEval scale sturm2 sExpr=some rankS2 := by decide +kernel
theorem checked2_8 : 0<rankQ2.re-(rankQ2.rad : ℤ) ∧ 0<rankS2.re-(rankS2.rad : ℤ) := by decide +kernel
end CatalanCore.Uniform.Root.G239.Curve.RankAnchors
