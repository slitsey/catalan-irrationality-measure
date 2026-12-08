module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Values
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open MeasureTheory Set Complex

def Component.multiplier : Component → ℂ
  | .realPart => 1
  | .imaginaryPart => -I
  | .negativeRealPart => -1

noncomputable def IntegralData.component (I : IntegralData) (c : Component) : IntegralData :=
  { I with numerator := fun t => c.multiplier*I.numerator t }

theorem component_integral (I : IntegralData) (c : Component) :
    (I.component c).value=c.multiplier*I.value := by
  unfold IntegralData.value IntegralData.component
  simp only
  simp_rw [mul_div_assoc]
  exact integral_const_mul c.multiplier _

theorem component_real_value (I : IntegralData) (c : Component) :
    (I.component c).value.re=c.value I.value := by
  rw [component_integral]
  cases c <;> simp [Component.multiplier,Component.value,Complex.mul_re]

theorem leaf_integral_component {n : ℕ} (leaf : Lowner.Numbers.Box.ValueLeaf n)
    (d : Lowner.CoverAux.Data) (x : Fin n → ℝ) :
    leafIntegral leaf d x = ((leafData leaf d x).component (leafComponent leaf)).value.re :=
  (component_real_value (leafData leaf d x) (leafComponent leaf)).symm

#print axioms component_real_value
#print axioms leaf_integral_component
end CatalanCore.Uniform.Decay.Machine.Direct
