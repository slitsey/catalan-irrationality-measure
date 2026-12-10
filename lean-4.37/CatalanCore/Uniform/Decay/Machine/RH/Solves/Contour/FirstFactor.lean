module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermBoundary
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermOuterRatios
@[expose] public section
set_option autoImplicit false
open Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def firstFactor {P : Parameters} (C : Curve P) (j : ℕ) (o : Offset P) (z : ℂ) : ℂ :=
  Complex.exp ((P.n0*j : ℝ)*(phase C 1 z-phase C 0 z))*Beta.z₂ z^(2*(Beta.tuple P j o).g)

theorem firstFactor_norm_reflection {P : Parameters} (C : Curve P) (j : ℕ) (o : Offset P)
    {z : ℂ} (hz : z.im ≠ 0) : ‖firstFactor C j o z‖ = ‖firstFactor C j o (star z)‖ := by
  have hupper {w : ℂ} (hw : 0 < w.im) : ‖firstFactor C j o w‖ = ‖firstFactor C j o (star w)‖ := by
    have hs : ¬0 ≤ (star w).im := by simp only [Complex.star_def,Complex.conj_im]; linarith
    have hp (a : Fin 4) : phase C a w = C.g a w := by rw [phase,if_pos hw.le]
    have hn (a : Fin 4) : phase C a (star w) = star (C.g a w) := by rw [phase,if_neg hs,star_star]
    unfold firstFactor
    simp only [hp,hn]
    rw [z₂_star_nonreal hw.ne']
    simp only [norm_mul,norm_zpow,norm_star,
      Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,
      Complex.star_def,Complex.conj_re,Complex.norm_conj,zero_mul,sub_zero]
  rcases lt_or_gt_of_ne hz with hn | hp
  · have hs : 0 < (star z).im := by simpa using neg_pos.mpr hn
    simpa only [star_star] using (hupper hs).symm
  · exact hupper hp

theorem PrimitiveDisc.upper_firstFactor_norm {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) (j : ℕ) (o : Offset P) {z : ℂ} (hz : z ∈ X.domain) (hi : 0 < z.im) :
    ‖firstFactor C j o z‖ =
      ‖Complex.exp ((P.n0*j : ℝ)*(X.upperG 1 z-X.upperG 0 z))*(z+X.root z)^(2*(Beta.tuple P j o).g)‖ := by
  unfold firstFactor
  rw [X.upper_match 1 z hz hi.le,X.upper_match 0 z hz hi.le,X.root_match z hz hi.le]
  rfl

theorem first_outer_coefficient_norm {P : Parameters} (C : Curve P) (j : ℕ) (o : Offset P) (z v : ℂ) :
    ‖outer C j z 1 1*(Beta.z₂ z^(2*(Beta.tuple P j o).g)*v)*(outer C j z 0 0)⁻¹‖ = ‖firstFactor C j o z‖*‖v‖ := by
  have hr := germOuter_ratio_norm C j (phase C) (phase C) z 1 0 (Beta.z₂ z^(2*(Beta.tuple P j o).g)*v)
  change ‖outer C j z 1 1*(Beta.z₂ z^(2*(Beta.tuple P j o).g)*v)*(outer C j z 0 0)⁻¹‖ = _ at hr
  rw [hr]
  simp only [firstFactor,norm_mul,mul_assoc]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof


