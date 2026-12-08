module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row13InnerData
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row13Inner
open CatalanCore.Uniform.Decay.CurveSign
#time theorem left1_checked :
    let C := (boxCertificate left.lo left.hi left.A left.B (left.residual equations certificate.tlo certificate.tlo) (left.jacobian equations certificate.tlo certificate.tlo) left.q)
    0<C.radius 1 ∧ C.rowBound 1≤C.contraction ∧
      (left.parameterDefect equations certificate.tlo certificate.tlo 1).magnitude / C.radius 1+C.rowBound 1<1 := by decide +kernel
#print axioms left1_checked
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row13Inner
