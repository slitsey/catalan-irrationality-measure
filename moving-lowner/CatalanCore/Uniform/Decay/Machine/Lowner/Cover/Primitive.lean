module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Differential
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Wedge
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter
open scoped Topology

private theorem upper_prod : upper = (Set.univ : Set ℝ) ×ℂ Set.Ioi 0 := by
  ext w
  simp [upper, Complex.mem_reProdIm]

/-- A normalized primitive on the upper cover, constructed by horizontal-vertical integration. -/
noncomputable def primitive (F : ℂ → ℂ) (w : ℂ) : ℂ := Complex.wedgeIntegral I w F

@[simp] theorem primitive_I (F : ℂ → ℂ) : primitive F I = 0 := by
  simp [primitive, Complex.wedgeIntegral]

theorem hasDerivAt_primitive {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upper)
    {w : ℂ} (hw : w ∈ upper) : HasDerivAt (primitive F) (F w) w := by
  have hp : DifferentiableOn ℂ F ((Set.univ : Set ℝ) ×ℂ Set.Ioi 0) := by rwa [← upper_prod]
  apply hp.isConservativeOn.hasDerivAt_wedgeIntegral_of_mem_reProdIm
    Set.ordConnected_univ Set.ordConnected_Ioi hp.continuousOn
  · rw [← upper_prod]; exact I_mem_upper
  · rw [← upper_prod]; exact upper_open.mem_nhds hw

theorem primitive_analyticAt {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upper)
    {w : ℂ} (hw : w ∈ upper) : AnalyticAt ℂ (primitive F) w := by
  exact DifferentiableOn.analyticAt (fun v hv =>
    (hasDerivAt_primitive hF hv).differentiableAt.differentiableWithinAt) (upper_open.mem_nhds hw)

/-- Deck-odd differentials have a deck-odd primitive normalized at the ramification point. -/
theorem primitive_odd {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upper)
    (hodd : ∀ w ∈ upper, F (deck w) * (w⁻¹)^2 = -F w) :
    ∀ w ∈ upper, primitive F (deck w) = -primitive F w := by
  let G : ℂ → ℂ := fun w => primitive F (deck w) + primitive F w
  have hG : ∀ w ∈ upper, HasDerivAt G 0 w := by
    intro w hw
    have hh := ((hasDerivAt_primitive hF (deck_mem_upper hw)).comp w
      (hasDerivAt_deck hw)).add (hasDerivAt_primitive hF hw)
    simpa only [hodd w hw, neg_add_cancel, Function.comp_def, Pi.add_def, G] using hh
  have hc : DifferentiableOn ℂ G upper := fun w hw => (hG w hw).differentiableAt.differentiableWithinAt
  have hz : upper.EqOn (deriv G) 0 := fun w hw => (hG w hw).deriv
  intro w hw
  have he := upper_open.is_const_of_deriv_eq_zero upper_convex.isPreconnected hc hz hw I_mem_upper
  have hi : G I = 0 := by simp [G]
  rw [hi] at he
  exact eq_neg_of_add_eq_zero_left he

#print axioms hasDerivAt_primitive
#print axioms primitive_odd

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux


