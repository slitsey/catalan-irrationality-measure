module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Deck
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex

 theorem coordinate_inverse {ξ η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    Primitive.w ξ η (ξ+(η/2)*(r-r⁻¹)) = r := by
  let a := Primitive.w ξ η (ξ+(η/2)*(r-r⁻¹))
  have ha := Primitive.w_positive ξ η (ξ+(η/2)*(r-r⁻¹)) hη
  have hrel : a-a⁻¹ = r-r⁻¹ := by
    dsimp only [a]
    rw [Primitive.w_sub_inv ξ η _ hη]
    field_simp [hη.ne']
    <;> ring
  have ha0 : a ≠ 0 := ha.ne'
  have hp : (a-r)*(a*r+1)=0 := by
    field_simp [ha0,hr.ne'] at hrel
    linear_combination hrel
  have hpos : 0 < a*r+1 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hpos.ne')

 theorem potential_real_trace (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    (hlog : Primitive.logarithmicMoment ξ η charges = 0) {r : ℝ} (hr : r ≠ 0) :
    (potential ξ η charges (r:ℂ)).re =
      if 0 < r then Primitive.U ξ η charges (ξ+(η/2)*(r-r⁻¹))
      else -Primitive.U ξ η charges (ξ+(η/2)*(r-r⁻¹)) := by
  by_cases hp : 0 < r
  · have he := potential_real_re ξ η charges (ξ+(η/2)*(r-r⁻¹)) hη
    rw [coordinate_inverse (ξ := ξ) hη hp] at he
    simpa only [if_pos hp] using he
  · rw [if_neg hp]
    have hn : r < 0 := lt_of_le_of_ne (le_of_not_gt hp) hr
    have hi : 0 < -r⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hn)
    have hx : ξ+(η/2)*(-r⁻¹-(-r⁻¹)⁻¹) = ξ+(η/2)*(r-r⁻¹) := by
      simp only [inv_neg,inv_inv]
      ring
    have hc : Primitive.w ξ η (ξ+(η/2)*(r-r⁻¹)) = -r⁻¹ := by
      rw [←hx]
      exact coordinate_inverse hη hi
    have hdeck : CoverAux.deck (Primitive.w ξ η (ξ+(η/2)*(r-r⁻¹)):ℂ) = (r:ℂ) := by
      rw [hc]
      simp [CoverAux.deck]
    rw [←hdeck]
    exact potential_deck_real_re ξ η charges _ hη hlog

#print axioms potential_real_trace
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace


