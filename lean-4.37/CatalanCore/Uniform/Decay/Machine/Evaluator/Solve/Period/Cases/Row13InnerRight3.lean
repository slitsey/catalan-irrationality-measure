module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row13InnerData
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row13Inner
open CatalanCore.Uniform.Decay.CurveSign
#time theorem right3_checked :
    let C := (boxCertificate right.lo right.hi right.A right.B (right.residual equations certificate.thi certificate.thi) (right.jacobian equations certificate.thi certificate.thi) right.q)
    0<C.radius 3 ∧ C.rowBound 3≤C.contraction ∧
      (right.parameterDefect equations certificate.thi certificate.thi 3).magnitude / C.radius 3+C.rowBound 3<1 := by decide +kernel
#print axioms right3_checked
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row13Inner
