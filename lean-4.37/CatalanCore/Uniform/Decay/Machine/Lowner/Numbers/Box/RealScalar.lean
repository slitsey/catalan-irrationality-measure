module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.GeometryPolynomial
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux
def realScalar {n : ℕ} (a : Scalar n) : ComplexScalar n := ⟨a,.const 0⟩
 theorem realScalar_value {n : ℕ} (a : Scalar n) (x : Fin n→ℝ) :
    (realScalar a).eval x=(a.eval x : ℂ) := by
  simp [realScalar,ComplexScalar.eval,Scalar.eval,Expr.value]
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
