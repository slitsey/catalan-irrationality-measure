module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroModel
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrameGerms

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix Metric Bornology CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem zero_ball_avoids_ends (e : Ends) {r : ℝ} (hcb : r < -e.cb) (hs : r < e.s₁)
    (p : ℝ × (Fin 4 → ℝ)) (hp : p ∈ e.endOrder) : (p.1 : ℂ) ∉ ball (0 : ℂ) r := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := e.order
  intro hz
  have habs : |p.1| < r := by simpa [mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs] using hz
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  simp only [Ends.endOrder, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hlo hhi <;> linarith

theorem zero_ball_not_cobounded (r : ℝ) : ball (0 : ℂ) r ∉ cobounded ℂ := by
  intro h
  obtain ⟨R, _, hR⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp h
  let M : ℝ := max 1 (max R r) + 1
  have hM : 0 < M := by dsimp [M]; have := le_max_left (1 : ℝ) (max R r); linarith
  have hRM : R ≤ M := by
    dsimp [M]
    have := (le_max_left R r).trans (le_max_right (1 : ℝ) (max R r))
    linarith
  have hrM : r < M := by
    dsimp [M]
    have := (le_max_right R r).trans (le_max_right (1 : ℝ) (max R r))
    linarith
  have hnorm : ‖(M : ℂ)‖ = M := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  have hmem := hR (show R ≤ ‖(M : ℂ)‖ by rw [hnorm]; exact hRM)
  have hlt : ‖(M : ℂ)‖ < r := by simpa [mem_ball, dist_eq_norm] using hmem
  rw [hnorm] at hlt
  linarith

theorem zeroModel_entry_bound (κ z : ℂ) (r a : Fin 4) :
    ‖zeroModel κ z r a‖ ≤ max 1 ‖zeroLower κ‖ := by
  unfold zeroModel
  split_ifs
  · fin_cases r <;> fin_cases a <;> simp <;> exact le_max_left _ _
  · exact (Matrix.norm_apply_le_linfty_opNorm _ _ _).trans (le_max_right _ _)

/-- The complete limiting row type on a zero disc; offsets enter only in the global power chart. -/
theorem zero_model_row (e : Ends) (P : Parameters) (o : Offset P) (parity : Fin 2)
    {κ : ℂ} (hκ : κ ≠ 0) (t : ℂ) {ρ : ℝ} (hcb : ρ < -e.cb) (hs : ρ < e.s₁)
    (v : ℤ) (r : Fin 4) :
    ModelRowOn e v (ball (0 : ℂ) ρ) (weights P o parity κ t)
      (fun a z => zeroModel κ z r a) := by
  constructor
  · intro a z hz
    have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
    have hM := (zeroModel_holo κ).analyticAt (hopen.mem_nhds hz.2)
    exact (SimpleEnd.frame_entry_analytic hM r a).differentiableAt.differentiableWithinAt
  · intro I x hx hxU a
    have hI := zeroBall_interval e hcb hs I x hx hxU
    subst I
    exact zeroModel_jump P o parity hκ t x r a
  · intro p hp hpin a
    exact False.elim (zero_ball_avoids_ends e hcb hs p hp hpin)
  · intro _ a
    exact ⟨max 1 ‖zeroLower κ‖, Eventually.of_forall (fun z _ => zeroModel_entry_bound κ z r a)⟩
  · intro h
    exact False.elim (zero_ball_not_cobounded ρ h)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
