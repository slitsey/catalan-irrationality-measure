module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Deck
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ExtensionDerivative
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.BoundaryCoordinates
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex

 theorem phase_deck_real_re (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ) (hη : 0 < η)
    (hlog : Primitive.logarithmicMoment ξ η charges = 0)
    (ht : ∀ q ∈ charges, t ≠ q.1) :
    (phase ξ η charges (CoverAux.deck (Primitive.w ξ η t:ℂ))).re =
      -(phase ξ η charges (Primitive.w ξ η t:ℂ)).re := by
  have hs : ((charges.map fun q => (q.2:ℂ)*Complex.log
      (ratio ξ η q.1 (CoverAux.deck (Primitive.w ξ η t:ℂ)))).sum).re =
      2*Primitive.logarithmicMoment ξ η charges-(charges.map fun q => q.2*Primitive.ell ξ η q.1 t).sum := by
    clear hlog
    induction charges with
    | nil => simp [Primitive.logarithmicMoment]
    | cons q qs ih =>
      have hqs : ∀ c ∈ qs, t ≠ c.1 := fun c hc => ht c (by simp [hc])
      simp only [List.map_cons,List.sum_cons,Complex.add_re]
      rw [ih hqs]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        log_ratio_deck_real_re ξ η q.1 t hη (ht q (by simp)),Primitive.logarithmicMoment,
        List.map_cons,List.sum_cons]
      ring
  rw [phase_real_re]
  unfold phase
  rw [Complex.add_re,hs,hlog]
  simp [Complex.mul_re]

 theorem regular_deck_coordinate (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    {t : ℝ} (ht : ∀ q ∈ charges, t ≠ q.1) :
    RegularReal ξ η charges (-(Primitive.w ξ η t)⁻¹) := by
  have hp := Primitive.w_positive ξ η t hη
  have hneg : -(Primitive.w ξ η t)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hp)
  refine ⟨hneg.ne,fun q hq => ⟨?_,?_⟩⟩
  · have hqpos := Primitive.w_positive ξ η q.1 hη
    linarith
  · intro he
    have h : (Primitive.w ξ η t)⁻¹ = (Primitive.w ξ η q.1)⁻¹ := neg_injective he
    have h' : Primitive.w ξ η t = Primitive.w ξ η q.1 := inv_injective h
    exact ht q hq (Primitive.w_injective ξ η hη h')

#print axioms phase_deck_real_re
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

