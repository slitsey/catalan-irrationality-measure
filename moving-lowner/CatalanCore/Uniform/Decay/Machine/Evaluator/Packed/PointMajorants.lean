module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Compile
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local.ParameterFactors
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing
/-- The point majorant reuses the very same signed parameter product as coefficient clearing. -/
theorem specializePolynomial_pointMajorants {n : ℕ} (p : List (Term n)) (xd : Fin n → ℚ) :
    (specializePolynomial xd p).pointMajorants=Guess.majorantCoefficients p (fun k => |xd k|) 1 := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    simp only [specializePolynomial,List.map_cons,List.foldr_cons,specializeTerm,
      EvaluatorSparse.abs_parameterProduct,Guess.majorantCoefficients,one_pow,mul_one] at *
    rw [ih]
#print axioms specializePolynomial_pointMajorants
end CatalanCore.Uniform.Decay.Machine.Fast.Packing
