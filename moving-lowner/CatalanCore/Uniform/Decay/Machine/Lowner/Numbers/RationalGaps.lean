module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Gaps

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
open Complex Set Filter Topology Polynomial CoverAux Band
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign} (n : Numbers D)

/-- Complementary-gap coefficients are rational half-integers, determined by
the finite sheet filter; they are coefficients of the endpoint arithmetic. -/
theorem gapWeight_rational {iv : ℝ × ℝ} (hi : iv ∈ n.gapPairs) :
    ∃ r : ℚ, n.gapWeight iv=(r : ℝ) := by
  classical
  let q := (iv.1+iv.2)/2
  have hq : q ∈ Ioo iv.1 iv.2 := by
    constructor <;> dsimp only [q] <;> linarith [(n.gap_pair_properties hi).1]
  have hreg := n.gap_point_regular hi hq
  obtain ⟨k,hk⟩ := rawPhase_gap_discrete n.data n.toNumbersAlgebra.certificate n.admissible
    n.toNumbersAlgebra.phase_spec.1.continuousOn n.toNumbersAlgebra.phase_spec.2.1 hreg.1
    (fun bv hb hqv => hreg.2 bv hb ⟨hqv.1.le,hqv.2.le⟩)
  obtain ⟨a,ha⟩ : ∃ a : ℚ, nodeDensity n.data.e q=(a : ℝ) := by
    unfold nodeDensity
    split_ifs
    · exact ⟨1,by norm_num⟩
    · exact ⟨1/2,by norm_num⟩
    · exact ⟨0,by norm_num⟩
  change ∃ r : ℚ, prospectiveDensity n.data n.toNumbersAlgebra.phase n.J q+nodeDensity n.data.e q=(r : ℝ)
  rw [prospectiveDensity_eq _ _ _ hreg.1]
  unfold rawDensity
  rw [hk,ha]
  by_cases hh : q<n.J
  · refine ⟨1+2*a+(k : ℚ)/2,?_⟩
    rw [sideFactor,if_pos hh]
    push_cast
    field_simp [Real.pi_ne_zero]
    <;> ring
  · refine ⟨1+2*a-(k : ℚ)/2,?_⟩
    rw [sideFactor,if_neg hh]
    push_cast
    field_simp [Real.pi_ne_zero]
    <;> ring

#print axioms gapWeight_rational
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
