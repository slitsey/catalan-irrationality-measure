module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorControl
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorLensRatio
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FirstFactorBound
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

theorem BandDisc.exterior_lensRatio_limit {P : Parameters} (hP : Admissible P) {C : Curve P} {δ : ℝ}
    (hδ : 0 < δ) (D : Lenses) {I : Fin 9} (hI : I = 0 ∨ I = 6 ∨ I = 8) {x : ℝ}
    {X : PrimitiveDisc C I x} (B : BandDisc X (exteriorLenses D I)) (hcontrol : ExteriorFirstControl D δ X B.radius)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ball (x : ℂ) B.radius \ marked C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 → ‖lensRatio C (exteriorLenses D I) D j t k o z-1‖ ≤ ε := by
  by_cases hi : I = 0
  · rcases hcontrol.1 hi with hleft | hneg
    · apply Eventually.of_forall
      intro j t ht k hk o z hz him
      have hb := B.exterior_lensRatio_norm D hI j t k o (hKU hz).1
      have he : firstCoupling D k z-exteriorCoupling I k = 0 := by
        simp [firstCoupling,exteriorCoupling,hi,hleft (hKU hz).1]
      rw [he,norm_zero,mul_zero] at hb
      exact hb.trans hε.le
    · obtain ⟨c,hc,A,hA,hbound⟩ := B.first_factor_bound hP 0 hK (fun z hz => (hKU hz).1)
        (fun z hz => by simpa only [sub_zero] using hneg z hz)
      have he := exponential_eventually_small hc hε (A := 8*A)
      filter_upwards [he] with j hj
      intro t ht k hk o z hz him
      have hk1 : ‖k‖ ≤ 1 := hk.trans (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Nat.cast_nonneg j)))
      have hα : ‖firstCoupling D k z-exteriorCoupling I k‖ ≤ 2 := by
        by_cases hl : z ∈ D.left
        · simp [firstCoupling,exteriorCoupling,hi,hl]
        · by_cases hr : z ∈ D.right
          · simp only [firstCoupling,hl,ite_false,hr,ite_true,exteriorCoupling,hi]
            exact (norm_sub_le k 1).trans (by simp only [norm_one]; linarith)
          · simp [firstCoupling,exteriorCoupling,hi,hl,hr]
      have hf := hbound j o z hz him
      simp only [neg_zero,zero_mul,Real.exp_zero,one_mul] at hf
      calc
        _ ≤ 4*‖firstFactor C j o z‖*‖firstCoupling D k z-exteriorCoupling I k‖ := B.exterior_lensRatio_norm D hI j t k o (hKU hz).1
        _ ≤ 4*‖firstFactor C j o z‖*2 := mul_le_mul_of_nonneg_left hα (by positivity)
        _ = 8*‖firstFactor C j o z‖ := by ring
        _ ≤ 8*(A*Real.exp (-c*j)) := mul_le_mul_of_nonneg_left hf (by norm_num)
        _ ≤ ε := by nlinarith [hj]
  · obtain ⟨hnleft,hright⟩ := hcontrol.2 hi
    rcases hright with hright | hneg
    · apply Eventually.of_forall
      intro j t ht k hk o z hz him
      have hb := B.exterior_lensRatio_norm D hI j t k o (hKU hz).1
      have he : firstCoupling D k z-exteriorCoupling I k = 0 := by
        have hl : z ∉ D.left := hnleft (hKU hz).1
        simp [firstCoupling,exteriorCoupling,hi,hl,hright (hKU hz).1]
      rw [he,norm_zero,mul_zero] at hb
      exact hb.trans hε.le
    · obtain ⟨c,hc,A,hA,hbound⟩ := B.first_factor_bound hP δ hK (fun z hz => (hKU hz).1) hneg
      have he := exponential_eventually_small hc hε (A := 4*A)
      filter_upwards [he] with j hj
      intro t ht k hk o z hz him
      have hα : ‖firstCoupling D k z-exteriorCoupling I k‖ ≤ ‖k‖ := by
        have hl : z ∉ D.left := hnleft (hKU hz).1
        by_cases hr : z ∈ D.right <;> simp [firstCoupling,exteriorCoupling,hi,hl,hr]
      have hf := hbound j o z hz him
      calc
        _ ≤ 4*‖firstFactor C j o z‖*‖firstCoupling D k z-exteriorCoupling I k‖ := B.exterior_lensRatio_norm D hI j t k o (hKU hz).1
        _ ≤ 4*‖firstFactor C j o z‖*‖k‖ := mul_le_mul_of_nonneg_left hα (by positivity)
        _ ≤ 4*‖firstFactor C j o z‖*Real.exp (-δ*j) := mul_le_mul_of_nonneg_left hk (by positivity)
        _ = 4*(Real.exp (-δ*j)*‖firstFactor C j o z‖) := by ring
        _ ≤ 4*(A*Real.exp (-c*j)) := mul_le_mul_of_nonneg_left hf (by norm_num)
        _ ≤ ε := by nlinarith [hj]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

