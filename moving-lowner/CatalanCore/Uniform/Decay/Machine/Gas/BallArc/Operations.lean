module

public import CatalanCore.Decay.ComplexEnergy
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Set Metric CatalanCore.Decay.ComplexEnergy

namespace BallArcAux

/-- Domination preserves a fixed ball majorant. -/
theorem dominated {μ ν : Measure ℂ} {b A α : ℝ}
    (hν : BallMajA ν b A α) (hμν : μ ≤ ν) : BallMajA μ b A α where
  b_pos := hν.b_pos
  A_nonneg := hν.A_nonneg
  α_pos := hν.α_pos
  supp := le_antisymm ((hμν _).trans_eq hν.supp) bot_le
  maj c r hr := (hμν _).trans (hν.maj c r hr)

/-- Enlarging the support ball and the coefficient preserves the majorant. -/
theorem enlarge {μ : Measure ℂ} {b A α b' A' : ℝ}
    (h : BallMajA μ b A α) (hbb : b ≤ b') (hAA : A ≤ A') : BallMajA μ b' A' α where
  b_pos := h.b_pos.trans_le hbb
  A_nonneg := h.A_nonneg.trans hAA
  α_pos := h.α_pos
  supp := measure_mono_null (compl_subset_compl.mpr (closedBall_subset_closedBall hbb)) h.supp
  maj c r hr := (h.maj c r hr).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAA (Real.rpow_nonneg hr _)))

/-- A zero summand, including empty finite sums. -/
theorem zero (b α : ℝ) (hb : 0 < b) (hα : 0 < α) : BallMajA 0 b 0 α := by
  refine ⟨hb, le_rfl, hα, by simp, ?_⟩
  intro c r hr
  simp

/-- Finite addition adds only the majorant coefficients. -/
theorem add {μ ν : Measure ℂ} {b A B α : ℝ}
    (hμ : BallMajA μ b A α) (hν : BallMajA ν b B α) :
    BallMajA (μ + ν) b (A+B) α := by
  refine ⟨hμ.b_pos, add_nonneg hμ.A_nonneg hν.A_nonneg, hμ.α_pos, ?_, ?_⟩
  · simp only [Measure.add_apply, hμ.supp, hν.supp, add_zero]
  · intro c r hr
    rw [Measure.add_apply]
    apply (add_le_add (hμ.maj c r hr) (hν.maj c r hr)).trans_eq
    rw [← ENNReal.ofReal_add (mul_nonneg hμ.A_nonneg (Real.rpow_nonneg hr _))
      (mul_nonneg hν.A_nonneg (Real.rpow_nonneg hr _))]
    congr 1
    ring

/-- Finite sums have a single common ball and exponent. -/
theorem finset_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure ℂ) (A : ι → ℝ)
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α)
    (h : ∀ i ∈ s, BallMajA (μ i) b (A i) α) :
    BallMajA (∑ i ∈ s, μ i) b (∑ i ∈ s, A i) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero b α hb hα
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Multiplying a measure by a nonnegative real multiplies its ball coefficient. -/
theorem smul {μ : Measure ℂ} {b A α : ℝ} (h : BallMajA μ b A α)
    (M : ℝ) (hM : 0 ≤ M) : BallMajA ((ENNReal.ofReal M) • μ) b (M*A) α := by
  refine ⟨h.b_pos, mul_nonneg hM h.A_nonneg, h.α_pos, ?_, ?_⟩
  · simp only [Measure.smul_apply, h.supp, smul_zero]
  · intro c r hr
    simp only [Measure.smul_apply, smul_eq_mul]
    apply (mul_le_mul le_rfl (h.maj c r hr) (by positivity) (by positivity)).trans_eq
    rw [← ENNReal.ofReal_mul hM]
    congr 1
    ring

/-- The support and its ball majorant give a finite total-mass bound. -/
theorem mass_le {μ : Measure ℂ} {b A α : ℝ} (h : BallMajA μ b A α) :
    μ univ ≤ ENNReal.ofReal (A * b^α) := by
  calc
    μ univ = μ (closedBall (0 : ℂ) b ∪ (closedBall (0 : ℂ) b)ᶜ) := by rw [union_compl_self]
    _ ≤ μ (closedBall (0 : ℂ) b) + μ (closedBall (0 : ℂ) b)ᶜ := measure_union_le _ _
    _ = μ (closedBall (0 : ℂ) b) := by rw [h.supp, add_zero]
    _ ≤ _ := h.maj 0 b h.b_pos.le

/-- A smaller positive exponent remains valid globally. The mass term pays for r≥1. -/
theorem smaller_exponent {μ : Measure ℂ} {b A α β : ℝ}
    (h : BallMajA μ b A α) (hβ : 0 < β) (hβα : β ≤ α) :
    BallMajA μ b (A + A*b^α) β := by
  have hmass : 0 ≤ A*b^α := mul_nonneg h.A_nonneg (Real.rpow_nonneg h.b_pos.le _)
  refine ⟨h.b_pos, add_nonneg h.A_nonneg hmass, hβ, h.supp, ?_⟩
  intro c r hr
  by_cases hr1 : r ≤ 1
  · apply (h.maj c r hr).trans
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' hr hr1 hβ.le hβα) h.A_nonneg).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hmass) (Real.rpow_nonneg hr _))
  · have h1 : 1 ≤ r^β := Real.one_le_rpow (le_of_not_ge hr1) hβ.le
    apply (measure_mono (subset_univ _) |>.trans (mass_le h)).trans
    apply ENNReal.ofReal_le_ofReal
    have ha : A*b^α ≤ A + A*b^α := le_add_of_nonneg_left h.A_nonneg
    calc
      A*b^α ≤ A + A*b^α := ha
      _ = (A + A*b^α)*1 := (mul_one _).symm
      _ ≤ (A + A*b^α)*r^β := mul_le_mul_of_nonneg_left h1 (add_nonneg h.A_nonneg hmass)

#print axioms dominated
#print axioms enlarge
#print axioms add
#print axioms finset_sum
#print axioms smul
#print axioms smaller_exponent

end BallArcAux
end CatalanCore.Uniform.Decay.Machine


