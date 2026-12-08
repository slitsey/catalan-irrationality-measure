module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row12FirstData
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row12First
open CatalanCore.Uniform.Decay.CurveSign
#time theorem right0_checked :
    let C := (boxCertificate right.lo right.hi right.A right.B (right.residual equations certificate.thi certificate.thi) (right.jacobian equations certificate.thi certificate.thi) right.q)
    0<C.radius 0 ∧ C.rowBound 0≤C.contraction ∧
      (right.parameterDefect equations certificate.thi certificate.thi 0).magnitude / C.radius 0+C.rowBound 0<1 := by decide +kernel
#print axioms right0_checked
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row12First
