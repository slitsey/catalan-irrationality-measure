module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.DiscAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GapGeometry
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ColumnGermDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FreeError
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem gap_disc {P : Parameters} (C : Curve P) {δ : ℝ} (D : Lenses) (hD : D.Adapted C δ)
    {I : Fin 9} (hI : I = 3 ∨ I = 5) {x : ℝ} (hx : x ∈ C.interval I)
    (hxmark : (x : ℂ) ∉ marked C) : ∃ X : PrimitiveDisc C I x, Nonempty (BandDisc X D) := by
  obtain ⟨rB,hrB,hgeo⟩ := gap_neighborhood C D hD hI hx
  exact disc_of_lens_geometry C D (bandCoupling I) hx hxmark rB hrB hgeo

theorem BandDisc.free_gap_error_eq {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) {I : Fin 9} (hI : I = 3 ∨ I = 5) {x : ℝ}
    {X : PrimitiveDisc C I x} (B : BandDisc X D) (j : ℕ) (t k : ℂ) (o : Offset P) (ht : ‖t‖ = 1)
    {z : ℂ} (hz : z ∈ ball (x : ℂ) B.radius) :
    germJump C I x X.upperG X.lowerG B.coupling X.root X.lowerRoot j t k o z-
      monomial (Solves.weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t) I z =
      if 0 ≤ x then single 2 3 (Complex.exp ((P.n0*j : ℝ)*(X.lowerG 2 z-X.upperG 3 z))*Seams.columnProduct (Beta.tuple P j o) z) else 0 := by
  have hR : AnalyticOnNhd ℂ (fun z => if 0 ≤ x then (single 2 3
      (Complex.exp ((P.n0*j : ℝ)*(X.lowerG 2 z-X.upperG 3 z))*Seams.columnProduct (Beta.tuple P j o) z) : Mat) else 0)
      (ball (x : ℂ) B.radius) := by
    intro w hw
    by_cases hx : 0 ≤ x
    · simp only [hx,ite_true]
      have hwX := B.subset_primitives hw
      have hc : AnalyticAt ℂ (fun v : ℂ => Complex.exp ((P.n0*j : ℝ)*(X.lowerG 2 v-X.upperG 3 v))*Seams.columnProduct (Beta.tuple P j o) v) w :=
        ((analyticAt_const.mul ((X.lower_analytic 2 w hwX).sub (X.upper_analytic 3 w hwX))).cexp').mul
        (columnProduct_analytic_ne (Beta.tuple P j o) (fun he => B.regular.2.1 (he ▸ hw)) (fun he => B.regular.2.2 (he ▸ hw))).1
      apply analyticAt_matrix_of_entries
      intro r a
      by_cases h2 : (2 : Fin 4) = r <;> by_cases h3 : (3 : Fin 4) = a
      all_goals first
        | simpa [Matrix.single_apply,h2,h3] using hc
        | simpa [Matrix.single_apply,h2,h3] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) w)
    · simp only [hx,ite_false]
      exact analyticAt_const
  have he := analytic_matrix_eqOn_of_real isOpen_ball (convex_ball (x : ℂ) B.radius).isPreconnected
    (mem_ball_self B.radius_pos) ((B.germJump_analytic j t k o ht).sub (B.modelJump_analytic j t o ht)) hR
  apply he _ hz
  intro y hy
  have hyX := B.subset_primitives hy
  simp only [Pi.sub_apply]
  rw [germJump_real X D B.coupling j t k o hyX ((B.geometry y hy).1 k) (B.raw_stable _ t k y hy y).symm]
  change Seams.jump C D j t k o I y-Seams.model P C j t o I y = _
  have hyI : y ∈ C.interval I := by simpa using X.real_interval y hyX
  rw [Seams.free_gap_error C D hD j t k o I hI hyI]
  simp only [real_ball_same_zero_side B.regular.2.1 hy,X.lowerG_real 2 hyX,X.upperG_real 3 hyX]
end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof



