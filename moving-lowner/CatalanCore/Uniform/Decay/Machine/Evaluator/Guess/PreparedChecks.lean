module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.StepCheck
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.PointMajorants
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Guess.PreparedChecks
open Fast.Packing
/-- Point boxes share their one majorant table; other boxes compute only the upper table. -/
def preparePair {n : ℕ} (p : List (Term n)) (xd wd : Fin n → ℚ) (lower : List ℚ) : MajorantPair :=
  if ∀ k, wd k=0 then ⟨lower,lower⟩ else
    ⟨majorantCoefficients p (fun k => |xd k|+wd k) 1,lower⟩
theorem preparePair_eq {n : ℕ} (p : List (Term n)) (xd wd : Fin n → ℚ) (lower : List ℚ)
    (hlower : lower=majorantCoefficients p (fun k => |xd k|) 1) :
    preparePair p xd wd lower=MajorantPair.prepare p xd wd := by
  unfold preparePair
  split
  · rename_i h
    have hf : (fun k => |xd k|+wd k)=(fun k => |xd k|) := by funext k; simp [h k]
    simp only [MajorantPair.prepare,hf,hlower]
  · simp only [MajorantPair.prepare,hlower]

def prepareFromIntegral {n : ℕ} (d : PreparedIntegral n) (wd : Fin n → ℚ) : StepMajorants :=
  ⟨preparePair d.source.P d.parameters wd d.residual.pointMajorants,
   preparePair (derivY d.source.P) d.parameters wd d.derivative.pointMajorants,
   preparePair d.source.num d.parameters wd d.numerator.pointMajorants,
   preparePair d.source.den d.parameters wd d.denominator.pointMajorants⟩
theorem prepareFromIntegral_eq {n : ℕ} (A : CurveIntegral n) (xd wd : Fin n → ℚ) :
    prepareFromIntegral (prepareIntegral A xd) wd=prepareStepMajorants A xd wd := by
  dsimp only [prepareFromIntegral,prepareIntegral,prepareStepMajorants]
  rw [preparePair_eq A.P xd wd _ (specializePolynomial_pointMajorants A.P xd),
    preparePair_eq (derivY A.P) xd wd _ (specializePolynomial_pointMajorants (derivY A.P) xd),
    preparePair_eq A.num xd wd _ (specializePolynomial_pointMajorants A.num xd),
    preparePair_eq A.den xd wd _ (specializePolynomial_pointMajorants A.den xd)]
#print axioms prepareFromIntegral_eq
end CatalanCore.Uniform.Decay.Machine.Guess.PreparedChecks
