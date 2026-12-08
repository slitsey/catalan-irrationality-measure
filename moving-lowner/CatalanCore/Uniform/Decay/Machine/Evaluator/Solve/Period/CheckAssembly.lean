module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Algebraic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period
open CatalanCore.Uniform.Decay.CurveSign

theorem Box.check_of_rows {n : ℕ} (b : Box n) (e : Fin n → Scalar (n+1)) (tlo thi : ℚ)
    (ho : tlo≤thi) (hI : b.B*b.A=1) (hq : 0≤b.q ∧ b.q<1)
    (hr : ∀ i, let C := boxCertificate b.lo b.hi b.A b.B (b.residual e tlo thi) (b.jacobian e tlo thi) b.q
      0<C.radius i ∧ C.rowBound i≤C.contraction ∧
        (b.parameterDefect e tlo thi i).magnitude / C.radius i+C.rowBound i<1) :
    b.check e tlo thi=true := by
  simp only [Box.check,defectCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,true_implies]
  refine ⟨ho,⟨⟨?_,hq⟩,hr⟩⟩
  intro i j
  have h := congrFun (congrFun hI i) j
  simpa only [boxCertificate,Matrix.mul_apply,Matrix.one_apply] using h

#print axioms Box.check_of_rows
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period
