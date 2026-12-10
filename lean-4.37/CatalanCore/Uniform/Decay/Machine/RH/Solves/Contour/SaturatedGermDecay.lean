module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SaturatedGerm
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OpeningBounds
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def saturatedGermExponent {P : Parameters} {C : Curve P} {x : ℝ}
    (X : PrimitiveDisc C 2 x) (z : ℂ) : ℝ := (P.n0 : ℝ)*(X.lowerG 0 z-X.upperG 1 z).re

theorem saturatedGermExponent_continuousAt {P : Parameters} {C : Curve P} {x : ℝ}
    (X : PrimitiveDisc C 2 x) {z : ℂ} (hz : z ∈ X.domain) : ContinuousAt (saturatedGermExponent X) z := by
  unfold saturatedGermExponent
  exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
    ((X.lower_analytic 0 z hz).sub (X.upper_analytic 1 z hz)).continuousAt)

theorem saturatedGermExponent_centre {P : Parameters} {C : Curve P} {x : ℝ}
    (X : PrimitiveDisc C 2 x) : saturatedGermExponent X x = -(P.n0 : ℝ)*C.lensPhase x := by
  have hx : x ∈ C.interval 2 := by simpa using X.real_interval x X.centre_mem
  have hs : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le,by linarith [hx.2,C.order.2.2.1]⟩
  unfold saturatedGermExponent
  rw [X.lower_value 0,X.upper_value 1,C.lensPhase_eq_real_diff hs]
  simp only [Complex.sub_re,Complex.star_def,Complex.conj_re]
  ring

theorem saturated_disc_with_decay {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) {x : ℝ} (hx : x ∈ C.interval 2) (hxmark : (x : ℂ) ∉ marked C) :
    ∃ X : PrimitiveDisc C 2 x, ∃ B : BandDisc X D,
      ∀ z ∈ ball (x : ℂ) B.radius, saturatedGermExponent X z < 0 := by
  obtain ⟨X,⟨B⟩⟩ := saturated_disc C D hD hx hxmark
  have hp : 0 < C.lensPhase x := (C.real_signs hP).2.2.2.2.2 x ⟨hx.1.le,hx.2⟩
  have hn : saturatedGermExponent X x < 0 := by
    rw [saturatedGermExponent_centre X]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hP.1)) hp
  have he := (saturatedGermExponent_continuousAt X X.centre_mem).eventually (Iio_mem_nhds hn)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨X,B.shrink (min B.radius r) (lt_min B.radius_pos hr) (min_le_left _ _),?_⟩
  intro z hz
  exact hs (ball_subset_ball (min_le_right B.radius r) hz)

theorem BandDisc.saturated_jump_limit {P : Parameters} (hP : Admissible P) {C : Curve P}
    {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) {x : ℝ} {X : PrimitiveDisc C 2 x}
    (B : BandDisc X D) (hneg : ∀ z ∈ ball (x : ℂ) B.radius, saturatedGermExponent X z < 0)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ball (x : ℂ) B.radius \ marked C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) → ∀ o z, z ∈ K → z.im ≠ 0 →
      ‖germJump C 2 x X.upperG X.lowerG B.coupling X.root X.lowerRoot j t k o z-
        monomial (Solves.weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t) 2 z‖ ≤ ε := by
  have hcont : ContinuousOn (saturatedGermExponent X) K :=
    fun z hz => (saturatedGermExponent_continuousAt X (B.subset_primitives (hKU hz).1)).continuousWithinAt
  obtain ⟨c,hc,hmargin⟩ := Seams.uniform_negative hK hcont (fun z hz => hneg z (hKU hz).1)
  have he := exponential_eventually_small hc hε (A := 4)
  filter_upwards [he] with j hj
  intro t ht k hk o z hz him
  rw [B.saturated_error_eq hP hD j t k o ht (hKU hz).1]
  have hr := germOuter_ratio_norm C j X.upperG X.lowerG z 0 1 1
  simp only [mul_one] at hr
  have hexp : (((P.n0*j : ℝ) : ℂ)*(X.lowerG 0 z-X.upperG 1 z)).re = (j : ℝ)*saturatedGermExponent X z := by
    simp only [saturatedGermExponent,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  calc
    _ ≤ 4*‖germOuter C j X.lowerG z 0 0*(germOuter C j X.upperG z 1 1)⁻¹‖ := Seams.norm_single_le _ _ _
    _ = 4*Real.exp ((j : ℝ)*saturatedGermExponent X z) := by rw [hr,Complex.norm_exp,hexp]
    _ ≤ 4*Real.exp (-c*j) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (hmargin z hz) (Nat.cast_nonneg (α := ℝ) j)]
    _ ≤ ε := hj

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
