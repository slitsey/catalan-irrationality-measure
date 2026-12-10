module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.Arithmetic
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local.ParameterProduct
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Guess
/-- Dense scalar Horner list, with ascending powers of W. -/
def evalMajorant : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a::cs, W => a+W*evalMajorant cs W
/-- Add one coefficient without forming rational powers in the evaluation loop. -/
def addMajorantCoeff : ℕ → ℚ → List ℚ → List ℚ
  | 0,a,[] => [a]
  | 0,a,b::bs => (a+b)::bs
  | j+1,a,[] => 0::addMajorantCoeff j a []
  | j+1,a,b::bs => b::addMajorantCoeff j a bs
private theorem eval_addMajorantCoeff (j : ℕ) (a W : ℚ) (cs : List ℚ) :
    evalMajorant (addMajorantCoeff j a cs) W=evalMajorant cs W+a*W^j := by
  induction j generalizing cs with
  | zero => cases cs <;> simp [addMajorantCoeff,evalMajorant] <;> ring
  | succ j ih => cases cs <;> simp [addMajorantCoeff,evalMajorant,ih,pow_succ] <;> ring
/-- Parameter products and all coefficient summation happen once, before marching. -/
def majorantCoefficients {n : ℕ} (p : List (Term n)) (X : Fin n → ℚ) (T : ℚ) : List ℚ :=
  p.foldr (fun m cs => addMajorantCoeff m.j
    ((|m.a|+|m.b|)*EvaluatorSparse.parameterProduct X m.e*T^m.i) cs) []
theorem eval_majorantCoefficients {n : ℕ} (p : List (Term n)) (X : Fin n → ℚ) (T W : ℚ) :
    evalMajorant (majorantCoefficients p X T) W=majorant p X T W := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    simp only [majorantCoefficients,List.foldr_cons,eval_addMajorantCoeff,
      majorant,List.map_cons,List.sum_cons,EvaluatorSparse.parameterProduct_eq] at *
    rw [ih]
    ring
structure MajorantPair where
  upper : List ℚ
  lower : List ℚ
def MajorantPair.prepare {n : ℕ} (p : List (Term n)) (xd wd : Fin n → ℚ) : MajorantPair :=
  ⟨majorantCoefficients p (fun k => |xd k|+wd k) 1,
   majorantCoefficients p (fun k => |xd k|) 1⟩
def MajorantPair.movementValue (c : MajorantPair) (W R : ℚ) : ℚ :=
  evalMajorant c.upper (W+R)-evalMajorant c.lower W
structure StepMajorants where
  residual : MajorantPair
  derivative : MajorantPair
  numerator : MajorantPair
  denominator : MajorantPair
def prepareStepMajorants {n : ℕ} (A : CurveIntegral n) (xd wd : Fin n → ℚ) : StepMajorants :=
  ⟨MajorantPair.prepare A.P xd wd,MajorantPair.prepare (derivY A.P) xd wd,
   MajorantPair.prepare A.num xd wd,MajorantPair.prepare A.den xd wd⟩
end CatalanCore.Uniform.Decay.Machine.Guess
