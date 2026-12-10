module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.InputPointBounds
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

theorem active_node_label_bound (F D u v old new : ℂ) (hF : 1≤‖F‖) (hD : ‖D‖≤3)
    (htransfer : F*v=D*u) (hold : ‖u-old‖≤1/1000)
    (hcheck : ‖F*new-D*old‖≤1/200) : ‖v-new‖<1/100 := by
  have he : F*(v-new)=D*(u-old)-(F*new-D*old) := by
    linear_combination htransfer
  calc
    ‖v-new‖ ≤ ‖F*(v-new)‖ := by
      rw [norm_mul]
      nlinarith [norm_nonneg (v-new)]
    _ ≤ ‖D*(u-old)‖+‖F*new-D*old‖ := by rw [he]; exact norm_sub_le _ _
    _ ≤ 3*(1/1000 : ℝ)+1/200 := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul hD hold (norm_nonneg _) (by norm_num)) hcheck
    _ < _ := by norm_num

#print axioms active_node_label_bound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
