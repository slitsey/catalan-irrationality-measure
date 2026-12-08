module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.Imaginary
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
open MeasureTheory Set
open CatalanCore.Uniform.Decay.CurveSign

/-- A checked evaluator result on a coefficient box containing the exact
solution's parameters, with the actual chosen branch and amplitude bound. -/
structure BoxEvaluation {n : ℕ} (A : CurveIntegral n) (x : Fin n → ℝ) (y : ℝ → ℂ) where
  lo : Fin n → ℚ
  hi : Fin n → ℚ
  settings : Params
  interval : ℚ×ℚ
  checked : evaluate A lo hi settings=some interval
  parameters : InBox lo hi x
  branch : A.IsBranch x y
  bounded : A.Bounded x y

namespace BoxEvaluation
variable {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {y : ℝ → ℂ}

def result (S : BoxEvaluation A x y) : RatInterval := pairInterval S.interval

theorem real_contains (S : BoxEvaluation A x y) :
    S.result.Contains (∫ t in Ioo (0:ℝ) 1,A.integrand x y t).re :=
  integral_enclosed A S.lo S.hi S.settings S.interval S.checked x S.parameters y S.branch S.bounded

theorem scaled_contains (S : BoxEvaluation A x y) (K : ℚ) {v : ℂ}
    (hv : (K:ℂ)*(∫ t in Ioo (0:ℝ) 1,A.integrand x y t)=v) :
    (S.result.scale K).Contains v.re :=
  value_enclosed A S.lo S.hi S.settings S.interval S.checked x S.parameters y S.branch S.bounded K hv

theorem imaginary_contains (S : BoxEvaluation (imagDescriptor A) x y) :
    S.result.Contains (∫ t in Ioo (0:ℝ) 1,A.integrand x y t).im := by
  have hh := S.real_contains
  rwa [imagDescriptor_integral_re] at hh

theorem scaled_imaginary_contains (S : BoxEvaluation (imagDescriptor A) x y) (K : ℚ) {v : ℂ}
    (hv : (K:ℂ)*(∫ t in Ioo (0:ℝ) 1,A.integrand x y t)=v) :
    (S.result.scale K).Contains v.im := by
  have hh := RatInterval.contains_scale S.imaginary_contains K
  rw [←hv]
  simpa [Complex.mul_im] using hh

/-- Form the imaginary certificate using the original branch/bound proofs
and an independently kernel-checked run of the rotated numerator. -/
def imaginary (S : BoxEvaluation A x y) (p : Params) (J : ℚ×ℚ)
    (h : evaluate (imagDescriptor A) S.lo S.hi p=some J) : BoxEvaluation (imagDescriptor A) x y where
  lo := S.lo
  hi := S.hi
  settings := p
  interval := J
  checked := h
  parameters := S.parameters
  branch := imagDescriptor_branch A x y S.branch
  bounded := imagDescriptor_bounded A x y S.bounded
end BoxEvaluation
#print axioms BoxEvaluation.scaled_contains
#print axioms BoxEvaluation.scaled_imaginary_contains
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
