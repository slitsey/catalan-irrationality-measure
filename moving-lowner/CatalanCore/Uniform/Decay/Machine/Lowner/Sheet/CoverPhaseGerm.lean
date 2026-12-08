module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Extension

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner

noncomputable def phaseExtension (ξ η : ℝ) (charges : List (ℝ × ℝ)) (u : ℝ) (w : ℂ) : ℂ :=
  (Real.pi : ℂ)*I + (charges.map fun q => (q.2 : ℂ)*Trace.logExtension ξ η q.1 u w).sum

/-- The existing logarithmic boundary germs also supply the phase extension. -/
theorem phaseExtension_spec (ξ η : ℝ) (charges : List (ℝ × ℝ)) (u : ℝ) (hη : 0 < η)
    (hu : Trace.RegularReal ξ η charges u) :
    AnalyticAt ℂ (phaseExtension ξ η charges u) (u : ℂ) ∧
      phaseExtension ξ η charges u (u : ℂ) = Trace.phase ξ η charges (u : ℂ) ∧
      phaseExtension ξ η charges u =ᶠ[𝓝[CoverAux.upper] (u : ℂ)] Trace.phase ξ η charges := by
  have hs : AnalyticAt ℂ (fun w => (charges.map fun q => (q.2 : ℂ)*Trace.logExtension ξ η q.1 u w).sum) (u : ℂ) ∧
      (charges.map fun q => (q.2 : ℂ)*Trace.logExtension ξ η q.1 u (u : ℂ)).sum =
      (charges.map fun q => (q.2 : ℂ)*Complex.log (Trace.ratio ξ η q.1 (u : ℂ))).sum ∧
      (fun w => (charges.map fun q => (q.2 : ℂ)*Trace.logExtension ξ η q.1 u w).sum) =ᶠ[𝓝[CoverAux.upper] (u : ℂ)]
      (fun w => (charges.map fun q => (q.2 : ℂ)*Complex.log (Trace.ratio ξ η q.1 w)).sum) := by
    induction charges with
    | nil => exact ⟨analyticAt_const,rfl,Filter.EventuallyEq.rfl⟩
    | cons q qs ih =>
      have hq := hu.2 q (by simp)
      have hqs : Trace.RegularReal ξ η qs u := ⟨hu.1,fun r hr => hu.2 r (by simp [hr])⟩
      obtain ⟨ha,hv,he⟩ := Trace.logExtension_spec ξ η q.1 u hη hq.1 hq.2
      obtain ⟨hsa,hsv,hse⟩ := ih hqs
      refine ⟨?_,?_,?_⟩
      · simpa only [List.map_cons,List.sum_cons] using (analyticAt_const.fun_mul ha).fun_add hsa
      · simp only [List.map_cons,List.sum_cons,hv,hsv]
      · filter_upwards [he,hse] with w hw hs
        simp only [List.map_cons,List.sum_cons,hw,hs]
  refine ⟨analyticAt_const.fun_add hs.1,?_,?_⟩
  · unfold phaseExtension Trace.phase
    rw [hs.2.1]
  · filter_upwards [hs.2.2] with w hw
    unfold phaseExtension Trace.phase
    rw [hw]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.phaseExtension_spec
