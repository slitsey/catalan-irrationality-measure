module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PhasesAtEnd
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.DiscGeometry
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RealSigns

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set CatalanMeasure.Parametric

theorem endpoint_coordinate_axes {P : Parameters} {C : Curve P} {k : Fin 6} (E : EndpointPhases C k) :
    ∀ᶠ x : ℝ in 𝓝 (endpointCentre C k),
      (E.f x).im = 0 ∧
      (x ∈ C.interval (bandInterval k) → (E.f x).re < 0) ∧
      (x ∈ C.interval (gapInterval k) → 0 < (E.f x).re) := by
  obtain ⟨c,hdc,hc⟩ := oriented_derivative_sign (bandRight k) E.f_germ E.f_derivative
    E.f_reflection E.f_orientation
  have hc0 : c ≠ 0 := by
    cases hr : bandRight k
    · have hp : 0 < c := by simpa [hr] using hc
      exact hp.ne'
    · have hn : c < 0 := by simpa [hr] using hc
      exact hn.ne
  have hsgn := real_coordinate_sign E.f_germ E.f_centre hdc hc0 E.f_reflection
  filter_upwards [hsgn] with x hx
  refine ⟨hx.1,?_,?_⟩
  · intro hband
    have hs := band_side C k hband
    cases hr : bandRight k
    · simp only [hr, Bool.false_eq_true, ite_false] at hc hs
      have hxe : x ≠ endpointCentre C k := ne_of_lt hs
      apply (hx.2 hxe).2.mpr
      exact mul_neg_of_pos_of_neg hc (sub_neg.mpr hs)
    · simp only [hr, ite_true] at hc hs
      have hxe : x ≠ endpointCentre C k := ne_of_gt hs
      apply (hx.2 hxe).2.mpr
      exact mul_neg_of_neg_of_pos hc (sub_pos.mpr hs)
  · intro hgap
    have hs := gap_side C k hgap
    cases hr : bandRight k
    · simp only [hr, Bool.false_eq_true, ite_false] at hc hs
      have hxe : x ≠ endpointCentre C k := ne_of_gt hs
      apply (hx.2 hxe).1.mpr
      exact mul_pos hc (sub_pos.mpr hs)
    · simp only [hr, ite_true] at hc hs
      have hxe : x ≠ endpointCentre C k := ne_of_lt hs
      apply (hx.2 hxe).1.mpr
      exact mul_pos_of_neg_of_neg hc (sub_neg.mpr hs)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
