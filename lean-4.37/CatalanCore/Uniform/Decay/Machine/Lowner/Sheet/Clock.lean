module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Primitive
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

/-- Analytic endpoint reparametrization of the positive Im-W level arc.
The real clock supplies its charge density. -/
structure ClockedLift (L : AnalyticLeg) (ξ η : ℝ) (W : ℂ → ℂ) where
  v : ℂ → ℂ
  v_hol : DifferentiableOn ℂ v L.W
  clock : ℝ → ℝ
  p : ℂ → ℂ
  p_hol : DifferentiableOn ℂ p L.W
  p_real : ∀ t ∈ Icc (0 : ℝ) 1, (p (t : ℂ)).im = 0
  p_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (p (t : ℂ)).re
  p_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (p (t : ℂ)).re
  clock_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt clock (p (t : ℂ)).re t
  clock_zero : clock 0 = 0
  v_upper : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (v (t : ℂ)).im
  project : ∀ τ ∈ L.W, projection ξ η (v τ) = L.γ τ
  level : ∀ t ∈ Ioo (0 : ℝ) 1, W (v (t : ℂ)) = (clock t : ℂ) * I

namespace ClockedLift
variable {L : AnalyticLeg} {ξ η : ℝ} {W : ℂ → ℂ} (C : ClockedLift L ξ η W)

theorem clock_strictMono : StrictMonoOn C.clock (Icc (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · exact fun t ht => (C.clock_deriv t ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using ht
    rw [(C.clock_deriv t (Ioo_subset_Icc_self ht')).deriv]
    exact C.p_pos t ht'

theorem clock_positive {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < C.clock t := by
  have hh := C.clock_strictMono (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (Ioo_subset_Icc_self ht) ht.1
  simpa only [C.clock_zero] using hh

/-- Differentiate W(v(t))=i clock(t) and cancel the projection derivative. -/
theorem phase_clock {Θ : ℂ → ℂ}
    (hW : ∀ w ∈ upper, HasDerivAt W (Θ w * deriv (projection ξ η) w) w)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Θ (C.v (t : ℂ)) * deriv L.γ (t : ℂ) = I * C.p (t : ℂ) := by
  have htW := L.Icc_subset t (Ioo_subset_Icc_self ht)
  have hv := (C.v_hol.differentiableAt (L.isOpen_W.mem_nhds htW)).hasDerivAt
  have hp := (differentiableAt_projection ξ η (C.v_upper t ht)).hasDerivAt.comp (t : ℂ) hv
  have hγ : HasDerivAt (fun τ => projection ξ η (C.v τ)) (deriv L.γ (t : ℂ)) (t : ℂ) := by
    apply (L.hasStrictDerivAt (Ioo_subset_Icc_self ht)).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [L.isOpen_W.mem_nhds htW] with τ hτ
    exact C.project τ hτ
  have hproj := hp.unique hγ
  have hw := ((hW _ (C.v_upper t ht)).comp (t : ℂ) hv).comp_ofReal
  have hclock := ((C.clock_deriv t (Ioo_subset_Icc_self ht)).ofReal_comp).mul_const I
  have hlevel : HasDerivAt (fun s : ℝ => W (C.v (s : ℂ))) (((C.p (t : ℂ)).re : ℂ) * I) t := by
    apply hclock.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact C.level s hs
  have hval := hw.unique hlevel
  have hpr : (((C.p (t : ℂ)).re : ℝ) : ℂ) = C.p (t : ℂ) := by
    apply Complex.ext
    · simp
    · simp only [ofReal_im, C.p_real t (Ioo_subset_Icc_self ht)]
  calc
    Θ (C.v (t : ℂ)) * deriv L.γ (t : ℂ) =
      Θ (C.v (t : ℂ)) * (deriv (projection ξ η) (C.v (t : ℂ)) * deriv C.v (t : ℂ)) := by rw [hproj]
    _ = (Θ (C.v (t : ℂ)) * deriv (projection ξ η) (C.v (t : ℂ))) * deriv C.v (t : ℂ) := by ring
    _ = (((C.p (t : ℂ)).re : ℝ) : ℂ) * I := hval
    _ = I * C.p (t : ℂ) := by rw [hpr]; ring

end ClockedLift
end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.ClockedLift.phase_clock
