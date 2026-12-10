module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.ReflectedWeights
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.OpeningBounds

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex CatalanMeasure.Parametric

theorem reflected_sq_norm (z : ℂ) : ‖Beta.sq (upperProjection z)‖ = ‖Beta.sq z‖ := by
  by_cases hz : 0 ≤ z.im
  · rw [upperProjection_eq_self hz]
  · have he : upperProjection z = (starRingEnd ℂ) z := by
      apply Complex.ext <;> simp [upperProjection, abs_of_neg (lt_of_not_ge hz)]
    rw [he, sq_star (ne_of_lt (lt_of_not_ge hz))]
    exact norm_star _

theorem reflected_ordinary {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    upperProjection z ≠ 0 ∧ upperProjection z ≠ 1 := by
  constructor
  · intro hh
    exact h0 ((upperProjection_eq_real_iff z 0).mp (by simpa using hh))
  · intro hh
    exact h1 ((upperProjection_eq_real_iff z 1).mp (by simpa using hh))

theorem inverse_rawRowWeight_reflection (P : Parameters) (j : ℕ) {t z : ℂ} (ht : ‖t‖ = 1)
    (h0 : z ≠ 0) (h1 : z ≠ 1) (right : Bool) :
    ‖(rawRowWeight (Beta.nominal P j) t right (upperProjection z))⁻¹‖ =
      ‖(rawRowWeight (Beta.nominal P j) t right z)⁻¹‖ := by
  rw [nominal_inverse_rawRowWeight_norm P j ht (reflected_ordinary h0 h1).1 (reflected_ordinary h0 h1).2,
    nominal_inverse_rawRowWeight_norm P j ht h0 h1, reflected_rowWeightRate, reflected_sq_norm]

theorem inverse_columnWeight_reflection (P : Parameters) (j : ℕ) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    let p := Beta.nominal P j
    ‖((upperProjection z) ^ p.b * (1 - upperProjection z) ^ p.q)⁻¹‖ =
      ‖(z ^ p.b * (1 - z) ^ p.q)⁻¹‖ := by
  dsimp
  rw [nominal_inverse_columnWeight_norm P j (reflected_ordinary h0 h1).1 (reflected_ordinary h0 h1).2,
    nominal_inverse_columnWeight_norm P j h0 h1, reflected_columnWeightRate]

/-- An active upper or reflected opening projects into the upper opening. -/
theorem upperProjection_mem_of_opening {U : Set ℂ} (hU : U ⊆ {z : ℂ | 0 < z.im})
    {z : ℂ} (hz : z ∈ U ∨ (starRingEnd ℂ) z ∈ U) : upperProjection z ∈ U := by
  rcases hz with hz | hz
  · rwa [upperProjection_eq_self (hU hz).le]
  · have hi := hU hz
    have him : z.im < 0 := by simpa using hi
    have he : upperProjection z = (starRingEnd ℂ) z := by
      apply Complex.ext <;> simp [upperProjection, abs_of_neg him]
    rwa [he]

/-- An estimate needed only where an opening is active bounds its signed coefficient everywhere. -/
theorem signedOpening_bound_of_active (U : Set ℂ) (v z : ℂ) (E F : ℝ) (hF : 0 ≤ F)
    (h : z ∈ U ∨ (starRingEnd ℂ) z ∈ U → ‖v⁻¹‖ * E ≤ F) :
    ‖signedOpening U v z‖ * E ≤ F := by
  unfold signedOpening
  split_ifs with hz hs
  · simpa only [norm_neg] using h (Or.inl hz)
  · exact h (Or.inr hs)
  · simpa using hF

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
