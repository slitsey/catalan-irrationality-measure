module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrameGerms

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Matrix
open scoped Matrix.Norms.Operator

def rowShears (a b : ℂ) : Mat :=
  !![1, 0, a, 0; 0, 1, b, 0; 0, 0, 1, 0; 0, 0, 0, 1]

def freeColumn (w : ℂ) : Mat :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, w; 0, 0, 0, 1]

theorem rowShears_mul (a b c d : ℂ) : rowShears a b * rowShears c d = rowShears (a+c) (b+d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rowShears, Matrix.mul_apply, Fin.sum_univ_succ, add_comm]

theorem rowShears_zero : rowShears 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rowShears, Matrix.one_apply]

theorem rowShears_unit (a b : ℂ) : IsUnit (rowShears a b) := by
  refine ⟨⟨rowShears a b, rowShears (-a) (-b), ?_, ?_⟩, rfl⟩
  all_goals rw [rowShears_mul]; simp [rowShears_zero]

theorem freeColumn_mul (a b : ℂ) : freeColumn a * freeColumn b =
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, a+b; 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [freeColumn, Matrix.mul_apply, Fin.sum_univ_succ, add_comm]

theorem freeColumn_unit (a : ℂ) : IsUnit (freeColumn a) := by
  have hmul (b : ℂ) : freeColumn b * freeColumn (-b) = 1 := by
    rw [freeColumn_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  refine ⟨⟨freeColumn a, freeColumn (-a), hmul a, ?_⟩, rfl⟩
  simpa only [neg_neg] using hmul (-a)

theorem rowShears_analytic {a b : ℂ → ℂ} {x : ℂ}
    (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x) :
    AnalyticAt ℂ (fun z => rowShears (a z) (b z)) x := by
  apply analyticAt_matrix_of_entries
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [rowShears]
  all_goals first | exact analyticAt_const | exact ha | exact hb

theorem freeColumn_analytic {w : ℂ → ℂ} {x : ℂ} (hw : AnalyticAt ℂ w x) :
    AnalyticAt ℂ (fun z => freeColumn (w z)) x := by
  apply analyticAt_matrix_of_entries
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [freeColumn]
  all_goals first | exact analyticAt_const | exact hw

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
