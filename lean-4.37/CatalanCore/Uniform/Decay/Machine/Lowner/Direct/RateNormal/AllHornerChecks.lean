module
public meta import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.KernelDecide
import all Init.Data.Rat.Basic
import all CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row
import all CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.Data
import all CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.Horner
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.AllHornerDiagnostics
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.Row3HornerCheck
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.HornerLiteralSound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RateNormal.Horner.Passed
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true

#time theorem row3_checked : Checks.row3=true := by exact Checks.Row3.normalized_rate_checked
#print axioms row3_checked

#time theorem row4_checked : Checks.row4=true := by kernel_decide_all
#print axioms row4_checked

#time theorem row5_checked : Checks.row5=true := by kernel_decide_all
#print axioms row5_checked

#time theorem row6_checked : Checks.row6=true := by kernel_decide_all
#print axioms row6_checked

#time theorem row7_checked : Checks.row7=true := by kernel_decide_all
#print axioms row7_checked

#time theorem row8_checked : Checks.row8=true := by kernel_decide_all
#print axioms row8_checked

#time theorem row9_checked : Checks.row9=true := by kernel_decide_all
#print axioms row9_checked

#time theorem row10_checked : Checks.row10=true := by kernel_decide_all
#print axioms row10_checked

#time theorem row12First_checked : Checks.row12First=true := by kernel_decide_all
#print axioms row12First_checked


#time theorem row13Inner_checked : Checks.row13Inner=true := by kernel_decide_all
#print axioms row13Inner_checked


#time theorem row14_checked : Checks.row14=true := by kernel_decide_all
#print axioms row14_checked

#time theorem row16_checked : Checks.row16=true := by kernel_decide_all
#print axioms row16_checked

#time theorem row17_checked : Checks.row17=true := by kernel_decide_all
#print axioms row17_checked

#time theorem row18_checked : Checks.row18=true := by kernel_decide_all
#print axioms row18_checked

#time theorem row19_checked : Checks.row19=true := by kernel_decide_all
#print axioms row19_checked

theorem all_checked : Checks.allChecks.all id=true := by
  simp only [Checks.allChecks,List.all_cons,List.all_nil,id_eq,row3_checked,row4_checked,row5_checked,row6_checked,row7_checked,row8_checked,row9_checked,row10_checked,row12First_checked,row13Inner_checked,row14_checked,row16_checked,row17_checked,row18_checked,row19_checked,Bool.true_and]
#print axioms all_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RateNormal.Horner.Passed
