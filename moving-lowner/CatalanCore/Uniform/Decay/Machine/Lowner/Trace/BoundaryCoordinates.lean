module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ExtensionDerivative
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Set Filter Topology
 theorem regular_coordinate (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    {t : ℝ} (ht : ∀ q ∈ charges, t ≠ q.1) : RegularReal ξ η charges (Primitive.w ξ η t) := by
  have hp := Primitive.w_positive ξ η t hη
  refine ⟨hp.ne', fun q hq => ⟨?_,?_⟩⟩
  · intro he
    exact ht q hq (Primitive.w_injective ξ η hη he)
  · have hqp := inv_pos.mpr (Primitive.w_positive ξ η q.1 hη)
    linarith

 theorem tipRoot_coordinate (ξ η t : ℝ) (hη : 0 < η) :
    CoverAux.tipRoot η (Primitive.w ξ η t:ℂ) = (Primitive.R ξ η t:ℂ) := by
  have h := congrArg (fun x : ℝ => (x:ℂ)) (Primitive.w_add_inv ξ η t hη)
  push_cast at h
  unfold CoverAux.tipRoot
  rw [h]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hη.ne']

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace
