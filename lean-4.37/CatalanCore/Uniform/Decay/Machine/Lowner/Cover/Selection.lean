module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Infinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Exhaustion

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set

private theorem real_projection_fiber {ξ η r s : ℝ} (hη : 0 < η) (hr : r ≠ 0) (hs : s ≠ 0)
    (he : ξ + (η/2)*(r-r⁻¹) = ξ + (η/2)*(s-s⁻¹)) : r = s ∨ r = -s⁻¹ := by
  have hh : r-r⁻¹ = s-s⁻¹ := mul_left_cancel₀ (ne_of_gt (half_pos hη)) (add_left_cancel he)
  field_simp [hr, hs] at hh
  have hf : (r-s)*(r*s+1) = 0 := by linear_combination hh
  rcases mul_eq_zero.mp hf with hf | hf
  · exact Or.inl (sub_eq_zero.mp hf)
  · right
    have hrs : r*s = -1 := by linear_combination hf
    calc
      r = r*s*s⁻¹ := by field_simp
      _ = (-1)*s⁻¹ := by rw [hrs]
      _ = -s⁻¹ := by ring

/-- The negative raw-lift anchor selects the deck lift as the unique possible finite end
of the positive locus. Only the physical zero of the real trace is used. -/
theorem selected_finite_end (ξ η J : ℝ) (hη : 0 < η) {boundary : ℝ → ℂ}
    (hphysical : ∀ r : ℝ, r ≠ 0 → (boundary r).re = 0 → ξ+(η/2)*(r-r⁻¹) = J)
    (hanchor : (boundary (Primitive.w ξ η J)).im < 0) :
    ∀ r : ℝ, r ≠ 0 → (boundary r).re = 0 → 0 ≤ (boundary r).im →
      r = -(Primitive.w ξ η J)⁻¹ := by
  have hs := Primitive.w_positive ξ η J hη
  have hp : ξ+(η/2)*(Primitive.w ξ η J-(Primitive.w ξ η J)⁻¹) = J := by
    rw [Primitive.w_sub_inv ξ η J hη]
    field_simp
    <;> ring
  intro r hr hz hi
  have hf := real_projection_fiber hη hr (ne_of_gt hs) ((hphysical r hr hz).trans hp.symm)
  rcases hf with hf | hf
  · rw [hf] at hi
    linarith
  · exact hf

/-- Point-crossing trace signs reduce the real boundary zero to the physical point J. -/
theorem physical_zero_of_trace (ξ η J : ℝ) {boundary : ℝ → ℂ} {U : ℝ → ℝ}
    (hU : ∀ t, U t = 0 → t = J)
    (hreal : ∀ r : ℝ, r ≠ 0 → (boundary r).re =
      if 0 < r then U (ξ+(η/2)*(r-r⁻¹)) else -U (ξ+(η/2)*(r-r⁻¹))) :
    ∀ r : ℝ, r ≠ 0 → (boundary r).re = 0 → ξ+(η/2)*(r-r⁻¹) = J := by
  intro r hr hz
  rw [hreal r hr] at hz
  split_ifs at hz
  · exact hU _ hz
  · exact hU _ (neg_eq_zero.mp hz)

#print axioms selected_finite_end
#print axioms physical_zero_of_trace

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
