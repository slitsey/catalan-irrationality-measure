module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Algebra

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- The lower constant frame for the free-swap weights near zero. -/
noncomputable def zeroLower (κ : ℂ) : Mat :=
  !![0, κ ^ 2, 0, 0; 1, 0, 0, 0; 0, 0, κ⁻¹ ^ 2, 0; 0, 0, 0, 1]

noncomputable def zeroLowerInverse (κ : ℂ) : Mat :=
  !![0, 1, 0, 0; κ⁻¹ ^ 2, 0, 0, 0; 0, 0, κ ^ 2, 0; 0, 0, 0, 1]

theorem zeroLower_mul_inverse {κ : ℂ} (hκ : κ ≠ 0) :
    zeroLower κ * zeroLowerInverse κ = 1 ∧ zeroLowerInverse κ * zeroLower κ = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [zeroLower, zeroLowerInverse, Matrix.mul_apply, Fin.sum_univ_succ, hκ]

theorem zeroLower_unit {κ : ℂ} (hκ : κ ≠ 0) : IsUnit (zeroLower κ) :=
  isUnit_iff_exists.mpr ⟨zeroLowerInverse κ, (zeroLower_mul_inverse hκ).1, (zeroLower_mul_inverse hκ).2⟩

noncomputable def zeroModel (κ : ℂ) (z : ℂ) : Mat :=
  if 0 ≤ z.im then 1 else zeroLower κ

theorem zeroModel_unit {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ) : IsUnit (zeroModel κ z) := by
  unfold zeroModel
  split_ifs
  · exact isUnit_one
  · exact zeroLower_unit hκ

/-- Either constant boundary frame is analytic away from the real line. -/
theorem halfPlane_frame_holo (A B : Mat) :
    DifferentiableOn ℂ (fun z : ℂ => if 0 ≤ z.im then A else B) {z : ℂ | z.im ≠ 0} := by
  intro z hz
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have heq : (fun w : ℂ => if 0 ≤ w.im then A else B) =ᶠ[𝓝 z] (fun _ => B) := by
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg] with w hw
      simp [not_le_of_gt hw]
    have hA : AnalyticAt ℂ (fun _ : ℂ => B) z := analyticAt_const
    exact (hA.congr heq.symm).differentiableAt.differentiableWithinAt
  · have heq : (fun w : ℂ => if 0 ≤ w.im then A else B) =ᶠ[𝓝 z] (fun _ => A) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos] with w hw
      simp [hw.le]
    have hA : AnalyticAt ℂ (fun _ : ℂ => A) z := analyticAt_const
    exact (hA.congr heq.symm).differentiableAt.differentiableWithinAt

theorem zeroModel_holo (κ : ℂ) : DifferentiableOn ℂ (zeroModel κ) {z | z.im ≠ 0} :=
  halfPlane_frame_holo 1 (zeroLower κ)

theorem zeroLower_weight (P : Parameters) (o : Offset P) (parity : Fin 2)
    {κ : ℂ} (hκ : κ ≠ 0) (t z : ℂ) (r a : Fin 4) :
    zeroLower κ r (Ends.sheet 3 a) * weights P o parity κ t 3 a z = (1 : Mat) r a := by
  fin_cases r <;> fin_cases a <;>
    simp [zeroLower, Ends.sheet, weights, Equiv.swap_apply_def, Matrix.one_apply, hκ]

theorem zeroModel_jump (P : Parameters) (o : Offset P) (parity : Fin 2)
    {κ : ℂ} (hκ : κ ≠ 0) (t : ℂ) (x : ℝ) (r a : Fin 4) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (x : ℂ) ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → zeroModel κ z r a = G z) ∧
      (z.im < 0 → zeroModel κ z r (Ends.sheet 3 a) * weights P o parity κ t 3 a z = G z) := by
  refine ⟨fun _ => (1 : Mat) r a, analyticAt_const, Eventually.of_forall ?_⟩
  intro z
  constructor
  · intro him
    simp [zeroModel, him.le]
  · intro him
    simpa [zeroModel, not_le_of_gt him] using zeroLower_weight P o parity hκ t z r a

/-- A sufficiently small zero disc meets only the free-swap interval. -/
theorem zeroBall_interval (e : Ends) {r : ℝ} (hcb : r < -e.cb) (hs : r < e.s₁)
    (I : Fin 9) (x : ℝ) (hx : x ∈ e.interval I) (hU : (x : ℂ) ∈ ball (0 : ℂ) r) : I = 3 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := e.order
  have habs : |x| < r := by simpa [mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs] using hU
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  fin_cases I <;> simp [Ends.interval] at hx
  all_goals first | rfl | linarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
