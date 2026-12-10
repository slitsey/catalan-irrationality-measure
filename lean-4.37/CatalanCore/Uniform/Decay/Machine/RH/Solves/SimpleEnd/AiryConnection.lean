module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ModelCore

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Matrix
open scoped Matrix.Norms.Operator

def openedMatrix (right upper : Bool) (A B : Mat2) : Mat2 :=
  if right = upper then B * !![1,0; 1,1] else A * !![1,0; -1,1]

theorem openedMatrix_jump {A B : Mat2} (h : A = B * !![1,1; 0,1]) (right : Bool) :
    openedMatrix right true A B = openedMatrix right false A B * bandSwap right := by
  cases right <;> simp only [openedMatrix, bandSwap, Bool.false_eq_true, ite_false, ite_true]
  all_goals rw [h]
  all_goals ext i j
  all_goals fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem openedAiry_jump (right : Bool) (z : ℂ) :
    openedMatrix right true (AiryProof.upper z) (AiryProof.lower z) =
      openedMatrix right false (AiryProof.upper z) (AiryProof.lower z) * bandSwap right :=
  openedMatrix_jump (AiryProof.jump z) right

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
