module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorError
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SingleAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermOuterRatios
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def exteriorRight (I : Fin 9) : Bool := if I = 0 then false else true

theorem exterior_fixed_error_real {P : Parameters} (C : Curve P) (D : Lenses) (I : Fin 9)
    (hI : I = 0 ∨ I = 6 ∨ I = 8) (j : ℕ) (t k : ℂ) (o : Offset P) {x : ℝ} (hx : x ∈ C.interval I) :
    Seams.jump C (exteriorLenses D I) j t k o I x-Seams.model P C j t o I x =
      single 0 2 (Seams.outerSide C j false x 0 0*rawRowWeight (Beta.tuple P j o) t (exteriorRight I) x*
        (Seams.outerSide C j true x 2 2)⁻¹) := by
  rcases hI with rfl | rfl | rfl
  · have hxx : x < -1 := lt_trans hx C.order.1
    have he := Seams.exterior_error C (exteriorLenses D 0) j t k o 0 (Or.inl rfl) hx (Or.inl hxx)
      (rawRowWeight (Beta.tuple P j o) t false x)
      (Beta.z₂ x^(2*(Beta.tuple P j o).g)*rawRowWeight (Beta.tuple P j o) t false x)
      (Seams.raw_jump_left _ t k hxx x)
    simpa [exteriorLenses,exteriorRight] using he
  · have hxx : 1 < x := hx.1
    have he := Seams.exterior_error C (exteriorLenses D 6) j t k o 6 (Or.inr (Or.inl rfl)) hx (Or.inr hxx)
      (rawRowWeight (Beta.tuple P j o) t true x)
      (k*Beta.z₂ x^(2*(Beta.tuple P j o).g)*rawRowWeight (Beta.tuple P j o) t true x)
      (Seams.raw_jump_right _ t k hxx x)
    simpa [exteriorLenses,exteriorRight,mul_comm,mul_left_comm,mul_assoc] using he
  · have hxx : 1 < x := lt_trans C.order.2.2.2.2.2.2.1 (lt_trans C.order.2.2.2.2.2.2.2 hx)
    have he := Seams.exterior_error C (exteriorLenses D 8) j t k o 8 (Or.inr (Or.inr rfl)) hx (Or.inr hxx)
      (rawRowWeight (Beta.tuple P j o) t true x)
      (k*Beta.z₂ x^(2*(Beta.tuple P j o).g)*rawRowWeight (Beta.tuple P j o) t true x)
      (Seams.raw_jump_right _ t k hxx x)
    simpa [exteriorLenses,exteriorRight,mul_comm,mul_left_comm,mul_assoc] using he

theorem germRawRow_real (p : Beta.Tuple) (t : ℂ) (right : Bool) (S : ℂ → ℂ) (x : ℝ)
    (hS : S x = Beta.sq x) : germRawRow p t right S x = rawRowWeight p t right x := by
  simp only [germRawRow,rawRowWeight,hS,Beta.z₂]

theorem BandDisc.exterior_error_eq {P : Parameters} {C : Curve P} (D : Lenses)
    {I : Fin 9} (hI : I = 0 ∨ I = 6 ∨ I = 8) {x : ℝ} {X : PrimitiveDisc C I x}
    (B : BandDisc X (exteriorLenses D I)) (j : ℕ) (t k : ℂ) (o : Offset P) (ht : ‖t‖ = 1)
    {z : ℂ} (hz : z ∈ ball (x : ℂ) B.radius) :
    germJump C I x X.upperG X.lowerG B.coupling X.root X.lowerRoot j t k o z-
      monomial (Solves.weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t) I z =
      single 0 2 (germOuter C j X.lowerG z 0 0*germRawRow (Beta.tuple P j o) t (exteriorRight I) X.root z*
        (germOuter C j X.upperG z 2 2)⁻¹) := by
  have hR : AnalyticOnNhd ℂ (fun z => (single 0 2 (germOuter C j X.lowerG z 0 0*
      germRawRow (Beta.tuple P j o) t (exteriorRight I) X.root z*(germOuter C j X.upperG z 2 2)⁻¹) : Mat))
      (ball (x : ℂ) B.radius) := by
    intro w hw
    have hwX := B.subset_primitives hw
    have hL := germOuter_analyticAt C j X.lowerG (fun a => X.lower_analytic a w hwX)
    have hU := germOuter_analyticAt C j X.upperG (fun a => X.upper_analytic a w hwX)
    have hne : germOuter C j X.upperG w 2 2 ≠ 0 := by simp [germOuter,Complex.exp_ne_zero]
    have hrow := germRawRow_analyticAt (Beta.tuple P j o) t (exteriorRight I)
      (fun he => B.regular.2.1 (he ▸ hw)) (fun he => B.regular.2.2 (he ▸ hw))
      (X.root_analytic w hwX) (X.root_ne w hwX) (B.root_sums w hw).1
    exact single_analyticAt 0 2 (((SimpleEnd.frame_entry_analytic hL 0 0).mul hrow).mul
      ((SimpleEnd.frame_entry_analytic hU 2 2).inv hne))
  have he := analytic_matrix_eqOn_of_real isOpen_ball (convex_ball (x : ℂ) B.radius).isPreconnected
    (mem_ball_self B.radius_pos) ((B.germJump_analytic j t k o ht).sub (B.modelJump_analytic j t o ht)) hR
  apply he _ hz
  intro y hy
  have hyX := B.subset_primitives hy
  simp only [Pi.sub_apply]
  rw [germJump_real X (exteriorLenses D I) B.coupling j t k o hyX ((B.geometry y hy).1 k) (B.raw_stable _ t k y hy y).symm]
  change Seams.jump C (exteriorLenses D I) j t k o I y-Seams.model P C j t o I y = _
  have hyI : y ∈ C.interval I := by simpa using X.real_interval y hyX
  rw [exterior_fixed_error_real C D I hI j t k o hyI,X.lowerOuter_real j hyX,X.upperOuter_real j hyX,
    germRawRow_real _ t (exteriorRight I) X.root y (X.root_match y hyX (by simp))]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
