module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Metric

/-- A compact contour has nested compact and open neighborhoods avoiding the finite marked set. -/
theorem compact_neighborhood {P : CatalanMeasure.Parametric.Parameters} (C : Curve P)
    {K : Set ℂ} (hK : IsCompact K) (hm : K ⊆ (marked C)ᶜ) :
    ∃ U V W : Set ℂ, IsCompact U ∧ U ⊆ (marked C)ᶜ ∧ IsOpen V ∧ V ⊆ U ∧
      IsCompact W ∧ W ⊆ V ∧ K ⊆ W ∧
      ∃ R > (0 : ℝ), ∀ z ∈ K, ball z R ⊆ W := by
  have hfinite : (marked C).Finite := by simp [marked]
  obtain ⟨R, hR, hsub⟩ := hK.exists_cthickening_subset_open hfinite.isClosed.isOpen_compl hm
  refine ⟨cthickening R K, thickening R K, cthickening (R / 2) K,
    hK.cthickening, hsub, isOpen_thickening, thickening_subset_cthickening R K,
    hK.cthickening, cthickening_subset_thickening' hR (half_lt_self hR) K,
    self_subset_cthickening K, R / 2, half_pos hR, ?_⟩
  intro z hz
  exact (ball_subset_thickening hz (R / 2)).trans (thickening_subset_cthickening (R / 2) K)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
