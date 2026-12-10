module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ReflectedArcs

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

 theorem boundary_odd_at {W : ℂ → ℂ} {r : ℝ} (hr : r ≠ 0)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (hp : ContinuousWithinAt W upper (r : ℂ))
    (hm : ContinuousWithinAt W upper (deck (r : ℂ))) :
    W (deck (r : ℂ)) = -W (r : ℂ) := by
  haveI := CoverAux.upper_nhds_real_neBot r
  have he : (fun w => -W w) =ᶠ[𝓝[upper] (r : ℂ)] (fun w => W (deck w)) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hodd w hw).symm
  exact tendsto_nhds_unique (hm.tendsto.comp (deck_tendsto_real hr)) ((hp.tendsto.neg).congr' he)

 theorem physicalPhase_real_im_right (L : AnalyticLeg) {ξ η J x : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ)+(η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hx : J < x)
    (charges : List (ℝ × ℝ)) :
    (physicalTheta L ξ η J (Trace.phase ξ η charges) (x : ℂ)).im =
      Real.pi*(1+Trace.rightWeight charges x) := by
  unfold physicalTheta
  rw [sheet_real_right L hη ha hJ hup hx,rawRealSheet_eq_coordinate]
  exact Trace.phase_real_im ξ η charges x hη

 theorem physicalPhase_real_im_left (L : AnalyticLeg) {ξ η J x : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ)+(η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hx : x < J)
    (charges : List (ℝ × ℝ)) (hxq : ∀ q ∈ charges, x ≠ q.1)
    (hodd : ∀ w ∈ upper, Trace.phase ξ η charges (deck w) = -Trace.phase ξ η charges w) :
    (physicalTheta L ξ η J (Trace.phase ξ η charges) (x : ℂ)).im =
      -Real.pi*(1+Trace.rightWeight charges x) := by
  have hm : ContinuousWithinAt (Trace.phase ξ η charges) upper (deck (Primitive.w ξ η x : ℂ)) := by
    simpa only [deck,ofReal_neg,ofReal_inv] using
      Trace.phase_continuousWithinAt ξ η charges (-(Primitive.w ξ η x)⁻¹) hη
        (regular_negative_coordinate ξ η x charges hη hxq)
  have ho := boundary_odd_at (Primitive.w_positive ξ η x hη).ne' hodd
    (Trace.phase_continuousWithinAt ξ η charges (Primitive.w ξ η x) hη
      (regular_positive_coordinate ξ η x charges hη hxq)) hm
  unfold physicalTheta
  rw [sheet_real_left L hη ha hJ hup hx,rawRealSheet_eq_coordinate,ho,Complex.neg_im,
    Trace.phase_real_im ξ η charges x hη]
  ring

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.physicalPhase_real_im_left
