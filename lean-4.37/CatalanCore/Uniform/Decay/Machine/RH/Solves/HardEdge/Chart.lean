module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.UpperMatching
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.MatchingReflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.LocalMatching
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.FirstPhase

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- One fixed symmetric hard-edge neighborhood carries the exact family and its uniform model. -/
theorem hard_edge_local {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) :
    ∃ U : Set ℂ, (-1 : ℂ) ∈ U ∧ Nonempty (Local P C δ D U) := by
  obtain ⟨X⟩ := curve_data C D hD
  obtain ⟨r₀, hr₀, c, hc, hphase⟩ := first_phase_margin hP C
  have hHpos : ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < (X.H z).re :=
    (Complex.continuous_re.continuousAt.comp (X.analytic (-1) X.center).2.1.continuousAt).eventually
      (lt_mem_nhds X.coefficient_center.2)
  have hgood := ((X.upper_frame_factorization hP hD).and (X.row_remainder_bound hP)).and
    ((X.normalized_frame_reflection hP hD).and hHpos)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.mp hgood
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  let U := X.domain ∩ ball (-1 : ℂ) r
  have hU : IsOpen U := X.domain_open.inter isOpen_ball
  have hcenter : (-1 : ℂ) ∈ U := ⟨X.domain_center, mem_ball_self hr⟩
  have hUX : U ⊆ X.domain := inter_subset_left
  have hlocal (z : ℂ) (hz : z ∈ U) :
      z ∈ ball (-1 : ℂ) r₁ :=
    lt_of_lt_of_le hz.2 (min_le_right r₀ r₁)
  have hUsym : ∀ z ∈ U, star z ∈ U := by
    intro z hz
    refine ⟨X.domain_reflected hz.1, ?_⟩
    have he : star z - (-1 : ℂ) = star (z - (-1 : ℂ)) := by simp only [star_sub, star_neg, star_one]
    rw [Metric.mem_ball, dist_eq_norm, he, norm_star]
    simpa only [Metric.mem_ball, dist_eq_norm] using hz.2
  refine ⟨U, hcenter, X.local_of_matching hP δ hU hUX ?_⟩
  apply X.matching_of_upper hUX hUsym
  · intro z hz him j hj t k o
    exact (hball (hlocal z hz)).2.1 hz.1 him j hj t k o
  · intro K hK hKU ε hε
    apply X.upper_matching hP hD hUX (fun z hz => (hball (hlocal z hz)).2.2) hc
      (fun z hz him => hphase z (lt_of_lt_of_le hz.2 (min_le_left r₀ r₁)) him)
    · intro z hz him j t k o
      exact (hball (hlocal z hz)).1.1 hz.1 him j t k o
    · intro z hz him j t o
      exact (hball (hlocal z hz)).1.2 (X.domain_subset hz.1) him j t o
    · exact hK
    · exact hKU
    · exact hε

#print axioms hard_edge_local

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

