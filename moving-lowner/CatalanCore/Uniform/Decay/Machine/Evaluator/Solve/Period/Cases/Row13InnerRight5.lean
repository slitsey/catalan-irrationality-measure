module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row13InnerData
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row13Inner
open CatalanCore.Uniform.Decay.CurveSign
#time theorem right5_checked :
    let C := (boxCertificate right.lo right.hi right.A right.B (right.residual equations certificate.thi certificate.thi) (right.jacobian equations certificate.thi certificate.thi) right.q)
    0<C.radius 5 ∧ C.rowBound 5≤C.contraction ∧
      (right.parameterDefect equations certificate.thi certificate.thi 5).magnitude / C.radius 5+C.rowBound 5<1 := by decide +kernel
#print axioms right5_checked
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row13Inner
