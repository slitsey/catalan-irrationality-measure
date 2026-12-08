module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Path.Ray

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner

open Set MeasureTheory
open scoped NNReal ENNReal
open PathAux

/-- Two bounded rectifiable pieces and two oppositely oriented vertical rays. -/
def splitReflected (γ : ℝ → ℂ) (x T : ℝ) : Contour :=
  [pathOn γ (Icc 0 T), pathOn (fun t : ℝ => (x : ℂ)+(t : ℂ)*Complex.I) (Ioi T),
   pathOn (fun t => star (γ t)) (Icc 0 T),
   pathOn (fun t : ℝ => (x : ℂ)+(t : ℂ)*(-Complex.I)) (Ioi T)]

/-- Splitting preserves the exact arclength measure, including reflection. -/
theorem reflectedContour_measure_split {γ : ℝ → ℂ} (hc : Continuous γ) {x T : ℝ}
    (hT : 0 ≤ T) (htail : ∀ t ≥ T, γ t = (x : ℂ)+(t : ℂ)*Complex.I) :
    (reflectedContour γ).measure = (splitReflected γ x T).measure := by
  have hv : Continuous (fun t : ℝ => (x : ℂ)+(t : ℂ)*Complex.I) := by fun_prop
  have hv' : Continuous (fun t : ℝ => (x : ℂ)+(t : ℂ)*(-Complex.I)) := by fun_prop
  have hc' : Continuous (fun t => star (γ t)) := hc.star
  have he := pathOn_congr_open hc hv isOpen_Ioi (sigma_Ioi T) (fun t ht => htail t ht.le)
  have he' := pathOn_congr_open hc' hv' isOpen_Ioi (sigma_Ioi T) (by
    intro t ht
    change star (γ t) = (x : ℂ)+(t : ℂ)*(-Complex.I)
    rw [htail t ht.le]
    simp)
  change (pathOn γ (Ioi 0)).measure + ((pathOn (fun t => star (γ t)) (Ioi 0)).measure + 0) = _
  rw [pathOn_split hc hT, pathOn_split hc' hT, he, he']
  simp only [splitReflected, Contour.measure, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  abel

/-- Pure geometric form of a bounded piece or a unit-speed vertical ray. -/
def FinitePiece (p : ContourPath) : Prop :=
  (∃ R ≥ (0 : ℝ), (∫⁻ t in p.J, ENNReal.ofReal ‖deriv p.γ t‖) ≠ ∞ ∧
    ∀ s ∈ p.support, ‖s.1‖ ≤ R) ∨
  (∃ (x : ℝ) (v : ℂ), (v = Complex.I ∨ v = -Complex.I) ∧
    p.γ = fun t : ℝ => (x : ℂ)+(t : ℂ)*v)

theorem splitReflected_finite {L : ℝ≥0} {γ : ℝ → ℂ} (hγ : LipschitzWith L γ) (x T : ℝ) :
    ∀ p ∈ splitReflected γ x T, FinitePiece p := by
  have hc' : Continuous (fun t => star (γ t)) := hγ.continuous.star
  have hγ' : LipschitzWith L (fun t => star (γ t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simpa only [Complex.star_def, Complex.dist_conj_conj] using hγ.dist_le_mul s t
  have hbounded {K : ℝ≥0} {f : ℝ → ℂ} (hf : LipschitzWith K f) : FinitePiece (pathOn f (Icc 0 T)) := by
    obtain ⟨R, hR⟩ := (isCompact_Icc.image hf.continuous).isBounded.exists_norm_le
    refine Or.inl ⟨max R 0, le_max_right _ _, bounded_length hf T, ?_⟩
    rintro s ⟨t, ht, rfl⟩
    exact (hR (f t) ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  intro p hp
  simp only [splitReflected, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact hbounded hγ
  · exact Or.inr ⟨x, Complex.I, Or.inl rfl, rfl⟩
  · exact hbounded hγ'
  · exact Or.inr ⟨x, -Complex.I, Or.inr rfl, rfl⟩

#print axioms reflectedContour_measure_split
#print axioms splitReflected_finite

end CatalanCore.Uniform.Decay.Machine.Lowner
