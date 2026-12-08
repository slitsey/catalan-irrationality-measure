module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.CheckAssembly
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row17Wide0
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row17Wide1
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row17Wide2
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row17Wide3
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row17Left0
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row17Left1
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row17Left2
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row17Left3
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row17Right0
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row17Right1
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row17Right2
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row17Right3
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row17
#time theorem inverse_checked : matrixB*matrixA=1 := by decide +kernel
theorem wide_checked : wide.check equations certificate.tlo certificate.thi=true := by
  apply Box.check_of_rows
  · decide +kernel
  · exact inverse_checked
  · decide +kernel
  · intro i
    fin_cases i
    · exact wide0_checked
    · exact wide1_checked
    · exact wide2_checked
    · exact wide3_checked
theorem left_checked : left.check equations certificate.tlo certificate.tlo=true := by
  apply Box.check_of_rows
  · decide +kernel
  · exact inverse_checked
  · decide +kernel
  · intro i
    fin_cases i
    · exact left0_checked
    · exact left1_checked
    · exact left2_checked
    · exact left3_checked
theorem right_checked : right.check equations certificate.thi certificate.thi=true := by
  apply Box.check_of_rows
  · decide +kernel
  · exact inverse_checked
  · decide +kernel
  · intro i
    fin_cases i
    · exact right0_checked
    · exact right1_checked
    · exact right2_checked
    · exact right3_checked
#time theorem algebraic_checked : certificate.check equations=true := by
  simp only [Certificate.check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨by decide +kernel,wide_checked⟩,left_checked⟩,right_checked⟩,
    by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩
#print axioms algebraic_checked
def productionCertificate : Certificate 4 :=
  { certificate with leftValue := ⟨(-26941865549004068538850845715124642786260989438593/5000000000000000000000000000000000000000000000000000000000000000000000 : ℚ),(-26941865549004068538850845715124642786260989438593/20000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩, rightValue := ⟨(26941865549004068538916297983486813500520470647323/20000000000000000000000000000000000000000000000000000000000000000000000 : ℚ),(26941865549004068538916297983486813500520470647323/5000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩ }
#time theorem production_algebraic_checked : productionCertificate.check equations=true := by
  simp only [Certificate.check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨by decide +kernel,wide_checked⟩,left_checked⟩,right_checked⟩,
    by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩
#print axioms production_algebraic_checked
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row17
