module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.GeometryPolynomial
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Numbers.Box

theorem complexScalar_parameter_continuous {T : Type*} [TopologicalSpace T] {n : ℕ}
    (a : ComplexScalar n) (X : T → (Fin n → ℝ)) (hX : Continuous X) :
    Continuous (fun x => a.eval (X x)) := by
  have hr := a.re.contDiff.continuous.comp hX
  have hi := a.im.contDiff.continuous.comp hX
  unfold ComplexScalar.eval
  exact (Complex.continuous_ofReal.comp hr).fun_add
    ((Complex.continuous_ofReal.comp hi).fun_mul continuous_const)

theorem polynomial_parameter_continuous {T : Type*} [TopologicalSpace T] {n : ℕ}
    (p : CoefficientPolynomial n) (X : T → (Fin n → ℝ)) (Z : T → ℂ)
    (hX : Continuous X) (hZ : Continuous Z) :
    Continuous (fun x => p.evalComplex (X x) (Z x)) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    exact (complexScalar_parameter_continuous a X hX).fun_add (hZ.fun_mul ih)

theorem interpreted_polynomial_parameter_continuous {T : Type*} [TopologicalSpace T] {n : ℕ}
    (p : CoefficientPolynomial n) (X : T → (Fin n → ℝ)) (Z : T → ℂ)
    (hX : Continuous X) (hZ : Continuous Z) :
    Continuous (fun x => (DivisionLists.interpret p (X x)).eval (Z x)) := by
  simpa only [DivisionLists.interpret_eval] using polynomial_parameter_continuous p X Z hX hZ

#print axioms interpreted_polynomial_parameter_continuous
end CatalanCore.Uniform.Decay.Machine.Direct
