module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row12FirstData
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row12First
open CatalanCore.Uniform.Decay.CurveSign
#time theorem wide3_checked :
    let C := (boxCertificate wide.lo wide.hi wide.A wide.B (wide.residual equations certificate.tlo certificate.thi) (wide.jacobian equations certificate.tlo certificate.thi) wide.q)
    0<C.radius 3 ∧ C.rowBound 3≤C.contraction ∧
      (wide.parameterDefect equations certificate.tlo certificate.thi 3).magnitude / C.radius 3+C.rowBound 3<1 := by decide +kernel
#print axioms wide3_checked
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row12First
