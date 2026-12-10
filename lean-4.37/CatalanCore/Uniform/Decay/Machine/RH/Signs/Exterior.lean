module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.ClosedUpperPaths

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Metric Bornology
open CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux

/-- Moving vertically upward from the closed upper half plane increases modulus. -/
theorem norm_le_of_vertical {z w : ℂ} (hz : 0 ≤ z.im)
    (hre : w.re = z.re) (him : z.im ≤ w.im) : ‖z‖ ≤ ‖w‖ := by
  have hs : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, hre]
    nlinarith
  nlinarith [norm_nonneg z, norm_nonneg w]

/-- The closed upper exterior joins every point to one fixed high point by two segments. -/
theorem lipJoined_upper_exterior {R H : ℝ} (hH : 0 < H) (hHR : R < H)
    {z : ℂ} (hz : 0 ≤ z.im) (hR : R < ‖z‖) :
    LipJoined {w : ℂ | 0 ≤ w.im ∧ R < ‖w‖} z ((H : ℂ) * Complex.I) := by
  let V : Set ℂ := {w | w.re = z.re ∧ z.im ≤ w.im}
  have hV : Convex ℝ V := ((convex_singleton z.re).linear_preimage Complex.reLm).inter
    ((convex_Ici z.im).linear_preimage Complex.imLm)
  have hVU : V ⊆ {w : ℂ | 0 ≤ w.im ∧ R < ‖w‖} := by
    intro w hw
    exact ⟨hz.trans hw.2, hR.trans_le (norm_le_of_vertical hz hw.1 hw.2)⟩
  let zH : ℂ := ⟨z.re, max H z.im⟩
  have hzV : z ∈ V := ⟨rfl, le_rfl⟩
  have hHV : zH ∈ V := ⟨rfl, le_max_right _ _⟩
  have hhigh : {w : ℂ | H ≤ w.im} ⊆ {w : ℂ | 0 ≤ w.im ∧ R < ‖w‖} := by
    intro w hw
    have hn : H ≤ ‖w‖ := hw.trans ((le_abs_self w.im).trans (Complex.abs_im_le_norm w))
    exact ⟨hH.le.trans hw, hHR.trans_le hn⟩
  have hfirst := (convex_lipJoined hV hzV hHV).mono hVU
  have hsecond := (convex_lipJoined (convex_halfSpace_im_ge H)
    (x := zH) (y := (H : ℂ) * Complex.I) (le_max_left H z.im) (by simp)).mono hhigh
  exact hfirst.trans hsecond

/-- An unbounded reachable set contains a point beyond every prescribed radius. -/
theorem exists_far_reachable {U : Set ℂ} {p : ℂ}
    (hun : ¬ IsBounded {z | LipJoined U p z}) (R : ℝ) :
    ∃ z : ℂ, LipJoined U p z ∧ R < ‖z‖ := by
  by_contra hn
  apply hun
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨R, ?_⟩
  intro z hz
  exact le_of_not_gt (fun h => hn ⟨z, hz, h⟩)

end CatalanCore.Uniform.Decay.Machine.RH
