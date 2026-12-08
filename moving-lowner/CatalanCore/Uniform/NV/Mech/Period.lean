module

public import CatalanCore.Uniform.Measure.Window

@[expose] public section

namespace CatalanCore.Uniform

/-- A family selected at each sufficiently large step also gives a window at
its native scale when the native scale is a fixed positive multiple of the step. -/
theorem nvWindow_of_nv0_period {Fam : PolyFamily} {step native : Fam.ι → ℕ}
    {m : ℕ} (hm : 0 < m) (hscale : ∀ i, Fam.Adm i → native i = m * step i)
    (h : HasNV0 Fam step) {μ a b : ℝ} (ha : 0 < a) (hab : a < b) :
    NVWindow Fam native μ a b := by
  have hmReal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hstep : NVWindow Fam step μ (a / m) (b / m) :=
    NVWindow.of_nv0 h (div_pos ha hmReal) ((div_lt_div_iff_of_pos_right hmReal).2 hab)
  filter_upwards [hstep] with q hq
  intro p hp
  obtain ⟨i, hi, hlo, hhi, hne⟩ := hq p hp
  refine ⟨i, hi, ?_, ?_, hne⟩
  · rw [hscale i hi, Nat.cast_mul]
    calc
      a * Real.log (q : ℝ) = (m : ℝ) * ((a / m) * Real.log (q : ℝ)) := by
        rw [← mul_assoc, mul_div_cancel₀ a hmReal.ne']
      _ ≤ (m : ℝ) * step i := mul_le_mul_of_nonneg_left hlo hmReal.le
  · rw [hscale i hi, Nat.cast_mul]
    calc
      (m : ℝ) * step i ≤ (m : ℝ) * ((b / m) * Real.log (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hhi hmReal.le
      _ = b * Real.log (q : ℝ) := by
        rw [← mul_assoc, mul_div_cancel₀ b hmReal.ne']

#print axioms NVWindow.of_nv0
#print axioms nvWindow_of_nv0_period

end CatalanCore.Uniform
