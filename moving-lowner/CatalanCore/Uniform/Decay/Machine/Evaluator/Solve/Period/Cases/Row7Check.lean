module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.CheckAssembly
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Wide0
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Wide1
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Wide2
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Wide3
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Wide4
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Wide5
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Left0
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Left1
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Left2
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Left3
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Left4
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Left5
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Right0
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Right1
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Right2
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Right3
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Right4
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Cases.Row7Right5
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row7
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
    · exact wide4_checked
    · exact wide5_checked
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
    · exact left4_checked
    · exact left5_checked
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
    · exact right4_checked
    · exact right5_checked
#time theorem algebraic_checked : certificate.check equations=true := by
  simp only [Certificate.check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨by decide +kernel,wide_checked⟩,left_checked⟩,right_checked⟩,
    by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩
#print axioms algebraic_checked
def productionCertificate : Certificate 6 :=
  { certificate with leftValue := ⟨(-52583085777408331392448898204008504185304035393121/50000000000000000000000000000000000000000000000000000000000000000000 : ℚ),(-52583085777408331392448898204008504185304035393121/200000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩, rightValue := ⟨(52583085777408331500822681395041300663201466337711/200000000000000000000000000000000000000000000000000000000000000000000 : ℚ),(52583085777408331500822681395041300663201466337711/50000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩ }
#time theorem production_algebraic_checked : productionCertificate.check equations=true := by
  simp only [Certificate.check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨by decide +kernel,wide_checked⟩,left_checked⟩,right_checked⟩,
    by decide +kernel⟩,by decide +kernel⟩,by decide +kernel⟩
#print axioms production_algebraic_checked
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period.Cases.Row7
