module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row12FirstData
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row12First
open CatalanCore.Uniform.Decay.CurveSign
#time theorem left5_checked :
    let C := (boxCertificate left.lo left.hi left.A left.B (left.residual equations certificate.tlo certificate.tlo) (left.jacobian equations certificate.tlo certificate.tlo) left.q)
    0<C.radius 5 ∧ C.rowBound 5≤C.contraction ∧
      (left.parameterDefect equations certificate.tlo certificate.tlo 5).magnitude / C.radius 5+C.rowBound 5<1 := by decide +kernel
#print axioms left5_checked
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row12First
