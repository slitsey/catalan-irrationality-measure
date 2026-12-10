module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

open Set Metric

/-- Move a real crossing slightly while avoiding any fixed finite set. -/
theorem real_endpoint_near (F : Set ℂ) (hF : F.Finite) (a l u ε : ℝ)
    (hl : l < a) (hu : a < u) (hε : 0 < ε) :
    ∃ x : ℝ, x ∈ Ioo l u ∧ dist (x : ℂ) (a : ℂ) < ε ∧ (x : ℂ) ∉ F := by
  have hlt : max l (a - ε) < min u (a + ε) := by
    apply lt_min
    · exact max_lt (hl.trans hu) (by linarith)
    · exact max_lt (by linarith) (by linarith)
  have hinf : (Ioo (max l (a - ε)) (min u (a + ε))).Infinite := Ioo_infinite hlt
  obtain ⟨x, hx, hxF⟩ := (hinf.sdiff (hF.image Complex.re)).nonempty
  have hxl : l < x := lt_of_le_of_lt (le_max_left _ _) hx.1
  have hxu : x < u := lt_of_lt_of_le hx.2 (min_le_left _ _)
  have hxε : |x - a| < ε := abs_lt.mpr ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hx.1],
    by linarith [lt_of_lt_of_le hx.2 (min_le_right _ _)]⟩
  refine ⟨x, ⟨hxl, hxu⟩, ?_, ?_⟩
  · simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hxε
  · intro hh
    exact hxF ⟨(x : ℂ), hh, rfl⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

