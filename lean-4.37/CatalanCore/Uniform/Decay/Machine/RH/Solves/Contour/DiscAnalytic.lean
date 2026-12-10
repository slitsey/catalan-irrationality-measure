module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.BandDisc
@[expose] public section
set_option autoImplicit false
open Set Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem BandDisc.germJump_analytic {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    {D : Lenses} {X : PrimitiveDisc C I x} (B : BandDisc X D) (j : ℕ) (t k : ℂ) (o : Offset P) (ht : ‖t‖ = 1) :
    AnalyticOnNhd ℂ (germJump C I x X.upperG X.lowerG B.coupling X.root X.lowerRoot j t k o)
      (ball (x : ℂ) B.radius) := by
  intro w hw
  have hwX := B.subset_primitives hw
  exact germJump_analyticAt C I x X.upperG X.lowerG B.coupling X.root X.lowerRoot j t k o
    (Weights.ne_zero_of_norm_eq_one ht) (fun he => B.regular.2.1 (he ▸ hw))
    (fun he => B.regular.2.2 (he ▸ hw)) (fun a => X.upper_analytic a w hwX)
    (fun a => X.lower_analytic a w hwX) (X.root_analytic w hwX) (X.lowerRoot_analyticAt hwX)
    (X.root_ne w hwX) (X.lowerRoot_ne hwX) (B.root_sums w hw).1 (B.root_sums w hw).2
    (B.raw_analytic _ t k w hw)

theorem BandDisc.modelJump_analytic {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    {D : Lenses} {X : PrimitiveDisc C I x} (B : BandDisc X D) (j : ℕ) (t : ℂ) (o : Offset P) (ht : ‖t‖ = 1) :
    AnalyticOnNhd ℂ (monomial (Solves.weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t) I)
      (ball (x : ℂ) B.radius) := by
  intro w hw
  exact monomial_analyticAt _ I w (fun a => (B.weights _ t (gapPhase_norm C j) ht o _ a w hw).1)

noncomputable def BandDisc.shrink {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    {D : Lenses} {X : PrimitiveDisc C I x} (B : BandDisc X D) (r : ℝ) (hr : 0 < r) (hrB : r ≤ B.radius) :
    BandDisc X D where
  coupling := B.coupling
  radius := r
  radius_pos := hr
  subset_primitives := fun z hz => B.subset_primitives (ball_subset_ball hrB hz)
  root_sums := fun z hz => B.root_sums z (ball_subset_ball hrB hz)
  geometry := fun z hz => B.geometry z (ball_subset_ball hrB hz)
  weights := fun κ t hκ ht o parity a z hz => B.weights κ t hκ ht o parity a z (ball_subset_ball hrB hz)
  regular := ⟨fun h => B.regular.1 (ball_subset_ball hrB h),fun h => B.regular.2.1 (ball_subset_ball hrB h),fun h => B.regular.2.2 (ball_subset_ball hrB h)⟩
  raw_analytic := fun p t k z hz => B.raw_analytic p t k z (ball_subset_ball hrB hz)
  raw_stable := fun p t k y hy w => B.raw_stable p t k y (ball_subset_ball hrB hy) w

theorem real_ball_same_zero_side {x y r : ℝ} (h0 : (0 : ℂ) ∉ ball (x : ℂ) r)
    (hy : (y : ℂ) ∈ ball (x : ℂ) r) : 0 ≤ y ↔ 0 ≤ x := by
  have hy' : |y-x| < r := by
    have he : (y : ℂ)-(x : ℂ) = ((y-x : ℝ) : ℂ) := by push_cast; rfl
    simpa only [mem_ball,dist_eq_norm,he,Complex.norm_real,Real.norm_eq_abs] using hy
  have hx' : r ≤ |x| := le_of_not_gt (by simpa [mem_ball,dist_eq_norm] using h0)
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at hx'
    have hy0 : 0 ≤ y := by linarith [(abs_lt.mp hy').1]
    exact iff_of_true hy0 hx
  · rw [abs_of_neg (lt_of_not_ge hx)] at hx'
    have hy0 : y < 0 := by linarith [(abs_lt.mp hy').2]
    exact iff_of_false (not_le.mpr hy0) hx

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
