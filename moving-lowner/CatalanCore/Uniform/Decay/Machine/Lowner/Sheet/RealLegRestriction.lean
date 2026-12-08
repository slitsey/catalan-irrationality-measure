module

public import CatalanCore.Uniform.Decay.Machine.CauchyRep

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex

/-- Restrict only the analytic neighborhood, retaining the entire geometric leg. -/
noncomputable def restrictLeg (L : AnalyticLeg) (U : Set ℂ) (hU : IsOpen U)
    (hIcc : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ U) : AnalyticLeg where
  γ := L.γ
  W := L.W ∩ U
  isOpen_W := L.isOpen_W.inter hU
  Icc_subset := fun t ht => ⟨L.Icc_subset t ht,hIcc t ht⟩
  differentiableOn := L.differentiableOn.mono inter_subset_left
  deriv_ne_zero := L.deriv_ne_zero
  injOn := L.injOn

@[simp] theorem restrictLeg_range (L : AnalyticLeg) (U : Set ℂ) (hU hIcc) :
    (restrictLeg L U hU hIcc).range = L.range := rfl
@[simp] theorem restrictLeg_arc (L : AnalyticLeg) (U : Set ℂ) (hU hIcc) :
    (restrictLeg L U hU hIcc).arc = L.arc := rfl
@[simp] theorem restrictLeg_transform (L : AnalyticLeg) (U : Set ℂ) (hU hIcc) (h : ℂ → ℂ) (z : ℂ) :
    legTransform (restrictLeg L U hU hIcc) h z = legTransform L h z := rfl

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.restrictLeg
