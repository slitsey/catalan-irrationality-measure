module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row13InnerData
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row13Inner
open CatalanCore.Uniform.Decay.CurveSign
#time theorem wide5_checked :
    let C := (boxCertificate wide.lo wide.hi wide.A wide.B (wide.residual equations certificate.tlo certificate.thi) (wide.jacobian equations certificate.tlo certificate.thi) wide.q)
    0<C.radius 5 ∧ C.rowBound 5≤C.contraction ∧
      (wide.parameterDefect equations certificate.tlo certificate.thi 5).magnitude / C.radius 5+C.rowBound 5<1 := by decide +kernel
#print axioms wide5_checked
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row13Inner
