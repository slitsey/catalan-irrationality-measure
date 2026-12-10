module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SaturatedDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SaturatedBound
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SingleAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermOuterRatios
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem BandDisc.saturated_error_eq {P : Parameters} (hP : Admissible P) {C : Curve P}
    {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) {x : ℝ} {X : PrimitiveDisc C 2 x}
    (B : BandDisc X D) (j : ℕ) (t k : ℂ) (o : Offset P) (ht : ‖t‖ = 1)
    {z : ℂ} (hz : z ∈ ball (x : ℂ) B.radius) :
    germJump C 2 x X.upperG X.lowerG B.coupling X.root X.lowerRoot j t k o z-
      monomial (Solves.weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t) 2 z =
      single 0 1 (germOuter C j X.lowerG z 0 0*(germOuter C j X.upperG z 1 1)⁻¹) := by
  have hR : AnalyticOnNhd ℂ (fun z => (single 0 1
      (germOuter C j X.lowerG z 0 0*(germOuter C j X.upperG z 1 1)⁻¹) : Mat)) (ball (x : ℂ) B.radius) := by
    intro w hw
    have hwX := B.subset_primitives hw
    have hL := germOuter_analyticAt C j X.lowerG (fun a => X.lower_analytic a w hwX)
    have hU := germOuter_analyticAt C j X.upperG (fun a => X.upper_analytic a w hwX)
    have hne : germOuter C j X.upperG w 1 1 ≠ 0 := by simp [germOuter,freePhase,Complex.exp_ne_zero]
    exact single_analyticAt 0 1 ((SimpleEnd.frame_entry_analytic hL 0 0).mul
      ((SimpleEnd.frame_entry_analytic hU 1 1).inv hne))
  have he := analytic_matrix_eqOn_of_real isOpen_ball (convex_ball (x : ℂ) B.radius).isPreconnected
    (mem_ball_self B.radius_pos) ((B.germJump_analytic j t k o ht).sub (B.modelJump_analytic j t o ht)) hR
  apply he _ hz
  intro y hy
  have hyX := B.subset_primitives hy
  simp only [Pi.sub_apply]
  rw [germJump_real X D B.coupling j t k o hyX ((B.geometry y hy).1 k) (B.raw_stable _ t k y hy y).symm]
  change Seams.jump C D j t k o 2 y-Seams.model P C j t o 2 y = _
  have hyI : y ∈ C.interval 2 := by simpa using X.real_interval y hyX
  rw [Seams.saturated_error hP C D hD j t k o hyI,X.lowerOuter_real j hyX,X.upperOuter_real j hyX]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
