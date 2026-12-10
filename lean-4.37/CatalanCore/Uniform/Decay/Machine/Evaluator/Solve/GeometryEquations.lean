module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.GeometryProgram
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.GeometryDiscriminant

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.SolveAux

namespace Scalar
 theorem promote_value {n m : ℕ} (e : Scalar n) (x : Fin n → ℝ) (v : Fin m → ℝ) :
    e.promote.value x v=e.eval x := by
  induction e with
  | const q => rfl
  | param j => rfl
  | integral j => exact Fin.elim0 j
  | add a b ha hb => simp only [promote,Expr.value,Scalar.eval,ha,hb]
  | mul a b ha hb => simp only [promote,Expr.value,Scalar.eval,ha,hb]
  | neg a ha => simp only [promote,Expr.value,Scalar.eval,ha]
end Scalar

namespace GeometryFormat

/-- Every constructor equation at an exact zero, independently of its implementation as a circuit. -/
theorem straight_equationRows_zero (f : GeometryFormat) (p : f.IntegralSettings)
    (Y : Fin f.periodCount → (Fin f.unknownCount → ℝ) → ℝ → ℂ)
    (x : Fin f.unknownCount → ℝ) (hlen : f.equationRows.length=f.unknownCount)
    (hx : (f.straightSystem p).value Y x=0) (e : Expr f.unknownCount f.periodCount)
    (he : e∈f.equationRows) : e.value x ((f.straightSystem p).integralValue Y x)=0 := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
  let j : Fin f.unknownCount := ⟨i.val,by simpa only [← hlen] using i.isLt⟩
  have h := congrFun hx j
  change (f.equationRows.getD i.val (.const 0)).value x ((f.straightSystem p).integralValue Y x)=0 at h
  rw [List.getD_eq_get f.equationRows (.const 0) i,hi] at h
  exact h

theorem straight_characteristicRows_zero (f : GeometryFormat) (p : f.IntegralSettings)
    (Y : Fin f.periodCount → (Fin f.unknownCount → ℝ) → ℝ → ℂ)
    (x : Fin f.unknownCount → ℝ) (hlen : f.equationRows.length=f.unknownCount)
    (hx : (f.straightSystem p).value Y x=0) (e : Scalar f.unknownCount)
    (he : e∈f.characteristicRows) : e.eval x=0 := by
  have h := f.straight_equationRows_zero p Y x hlen hx e.promote
    (List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩))
  simpa only [Scalar.promote_value] using h

/-- The period entries mean old-period zero and opened-probe period rho/2. -/
theorem straight_period_values (f : GeometryFormat) (p : f.IntegralSettings)
    (Y : Fin f.periodCount → (Fin f.unknownCount → ℝ) → ℝ → ℂ)
    (x : Fin f.unknownCount → ℝ) (hlen : f.equationRows.length=f.unknownCount)
    (hx : (f.straightSystem p).value Y x=0) (j : Fin f.periodCount) :
    (f.straightSystem p).integralValue Y x j=if j.val=0 then 0 else (f.rho : ℝ)/2 := by
  have h := f.straight_equationRows_zero p Y x hlen hx
    (if j.val=0 then Expr.integral j else Expr.add (.integral j) (.const (-f.rho/2)))
    (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  by_cases hj : j.val=0
  · simpa only [hj,ite_true,Expr.value] using h
  · simp only [hj,ite_false,Expr.value,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] at h ⊢
    linarith

/-- All long-division remainder coefficients have zero real part. -/
theorem straight_remainder_zero (f : GeometryFormat) (p : f.IntegralSettings)
    (Y : Fin f.periodCount → (Fin f.unknownCount → ℝ) → ℝ → ℂ)
    (x : Fin f.unknownCount → ℝ) (hlen : f.equationRows.length=f.unknownCount)
    (hx : (f.straightSystem p).value Y x=0) (a : ComplexScalar f.unknownCount)
    (ha : a∈f.quotientRemainder.2) : a.re.eval x=0 := by
  apply f.straight_characteristicRows_zero p Y x hlen hx
  exact List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)

#print axioms straight_characteristicRows_zero
#print axioms straight_period_values
#print axioms straight_remainder_zero
end GeometryFormat
end CatalanCore.Uniform.Decay.Machine.SolveAux
