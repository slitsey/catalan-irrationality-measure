module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Types
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Certificate
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.CoordinateRows
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Certificate
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux SolveAux.Period
open CatalanCore.Uniform.Decay.CurveSign

/-- Pure data for one algebraic family and its direct period receipts.
The coordinate expressions restore the original geometric unknowns. -/
structure PeriodCertificate where
  dimension : ℕ
  n : ℕ
  coordinates : Fin dimension → Scalar (n+1)
  rows : List (Scalar dimension)
  algebra : Certificate n
  leftIntegral : IntegralCertificate
  rightIntegral : IntegralCertificate
  familyIntegral : IntegralCertificate
  leftCache : KernelCache := ⟨0,[]⟩
  rightCache : KernelCache := ⟨0,[]⟩

namespace PeriodCertificate

def equations (c : PeriodCertificate) : Fin c.n → Scalar (c.n+1) :=
  fun i => substitute c.coordinates (c.rows.getD i.val (.const 0))

/-- The producer's direct integral checker is instantiated once by the backend.
The family receipt also supplies uniform residual control for continuity. -/
def check (c : PeriodCertificate) (integralCheck : IntegralCertificate → Bool) : Bool :=
  decide (c.rows.length=c.n) && c.algebra.check c.equations &&
    integralCheck c.leftIntegral && integralCheck c.rightIntegral && integralCheck c.familyIntegral &&
    decide (c.algebra.leftValue.lo ≤ c.leftIntegral.target.1 ∧
      c.leftIntegral.target.2 ≤ c.algebra.leftValue.hi ∧
      c.algebra.rightValue.lo ≤ c.rightIntegral.target.1 ∧
      c.rightIntegral.target.2 ≤ c.algebra.rightValue.hi)

theorem check_spec (c : PeriodCertificate) (f : IntegralCertificate → Bool) (h : c.check f=true) :
    c.rows.length=c.n ∧ c.algebra.check c.equations=true ∧
    f c.leftIntegral=true ∧ f c.rightIntegral=true ∧ f c.familyIntegral=true ∧
    (c.algebra.leftValue.lo ≤ c.leftIntegral.target.1 ∧
      c.leftIntegral.target.2 ≤ c.algebra.leftValue.hi ∧
      c.algebra.rightValue.lo ≤ c.rightIntegral.target.1 ∧
      c.rightIntegral.target.2 ≤ c.algebra.rightValue.hi) := by
  simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

noncomputable def restore (c : PeriodCertificate) (x : Fin (c.n+1) → ℝ) : Fin c.dimension → ℝ :=
  fun j => (c.coordinates j).eval x

theorem rows_zero (c : PeriodCertificate) (h : c.rows.length=c.n)
    (x : Fin (c.n+1) → ℝ) (he : ∀ i,(c.equations i).eval x=0) :
    ∀ e∈c.rows,e.eval (c.restore x)=0 :=
  original_rows_zero c.rows c.coordinates h x he

#print axioms check_spec
#print axioms rows_zero
end PeriodCertificate
end CatalanCore.Uniform.Decay.Machine.Direct
