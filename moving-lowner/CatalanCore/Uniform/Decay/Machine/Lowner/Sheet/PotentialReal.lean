module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PotentialDerivative
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Trace

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner

/-- The physical potential has the raw -2U trace on and to the right of J. -/
theorem reflectedPotential_real_right (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (charges : List (ℝ × ℝ)) (hUj : Primitive.U ξ η charges J = 0)
    {x : ℝ} (hx : J ≤ x) :
    reflectedPotential L ξ η J (Trace.potential ξ η charges) (x : ℂ) = -2 * Primitive.U ξ η charges x := by
  rcases eq_or_lt_of_le hx with he | he
  · subst x
    rw [reflectedPotential_eq_upper L ξ η J _ (by simp)]
    have hm : (J : ℂ) ∈ L.range := ⟨1, by norm_num, by simpa using hJ⟩
    simp only [upperPotential, if_pos hm, hUj, mul_zero]
  · rw [reflectedPotential_eq_primitive L ξ η J _ (by simp) (real_not_mem_arc L hJ hup he.ne')]
    exact physical_primitive_real_re_right L hη ha hJ hup he charges

theorem reflectedPotential_real_left (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (charges : List (ℝ × ℝ)) (hm : Primitive.logarithmicMoment ξ η charges = 0)
    {x : ℝ} (hx : x < J) :
    reflectedPotential L ξ η J (Trace.potential ξ η charges) (x : ℂ) = 2 * Primitive.U ξ η charges x := by
  rw [reflectedPotential_eq_primitive L ξ η J _ (by simp) (real_not_mem_arc L hJ hup hx.ne)]
  exact physical_primitive_real_re_left L hη ha hJ hup hx charges hm

/-- The scalar boundary signs transfer to the physical potential on the entire real axis. -/
theorem reflectedPotential_real_nonpos (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (charges : List (ℝ × ℝ)) (hm : Primitive.logarithmicMoment ξ η charges = 0)
    (hUj : Primitive.U ξ η charges J = 0)
    (hleft : ∀ x < J, Primitive.U ξ η charges x ≤ 0)
    (hright : ∀ x, J < x → 0 ≤ Primitive.U ξ η charges x) (x : ℝ) :
    reflectedPotential L ξ η J (Trace.potential ξ η charges) (x : ℂ) ≤ 0 := by
  rcases lt_trichotomy x J with hl | he | hr
  · rw [reflectedPotential_real_left L hη ha hJ hup charges hm hl]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hleft x hl)
  · subst x
    rw [reflectedPotential_real_right L hη ha hJ hup charges hUj le_rfl, hUj, mul_zero]
  · rw [reflectedPotential_real_right L hη ha hJ hup charges hUj hr.le]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hright x hr)

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.reflectedPotential_real_nonpos
