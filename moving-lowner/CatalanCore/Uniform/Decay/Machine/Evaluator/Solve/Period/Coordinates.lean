module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Scalar
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period

def substitute {n k : ℕ} (p : Fin n → Scalar k) : Scalar n → Scalar k
  | .const c => .const c
  | .param j => p j
  | .integral j => Fin.elim0 j
  | .add a b => .add (substitute p a) (substitute p b)
  | .mul a b => .mul (substitute p a) (substitute p b)
  | .neg a => .neg (substitute p a)

theorem substitute_eval {n k : ℕ} (p : Fin n → Scalar k) (e : Scalar n) (x : Fin k → ℝ) :
    (substitute p e).eval x=e.eval (fun j => (p j).eval x) := by
  induction e with
  | const c => rfl
  | param j => rfl
  | integral j => exact Fin.elim0 j
  | add a b ha hb => simpa only [substitute,Scalar.eval,Expr.value] using congrArg₂ (·+·) ha hb
  | mul a b ha hb => simpa only [substitute,Scalar.eval,Expr.value] using congrArg₂ (·*·) ha hb
  | neg a ha => simpa only [substitute,Scalar.eval,Expr.value] using congrArg Neg.neg ha

#print axioms substitute_eval
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period
