module
public import Mathlib
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns

theorem period_sign_from_error (period integral rounding rootError roundingError threshold : ℝ)
    (positive : Bool) (he : |period+integral|≤rootError)
    (hi : threshold-rounding≤ if positive then -integral else integral)
    (hr : rounding≤roundingError) (hm : rootError+roundingError<threshold) :
    if positive then 0<period else period<0 := by
  have hh := abs_le.mp he
  cases positive <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hi ⊢
  · linarith [hh.1,hh.2]
  · linarith [hh.1,hh.2]
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
