module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.LensRatio
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FirstFactor
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Conjugation
@[expose] public section
set_option autoImplicit false
open Set Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

noncomputable def firstCoupling (D : Lenses) (k z : ℂ) : ℂ := if z ∈ D.left then 1 else if z ∈ D.right then k else 0

theorem lensMatrix_no_openings (P : Parameters) (D : Lenses) (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ)
    (hl : z ∉ D.rowLeft) (hls : star z ∉ D.rowLeft) (hr : z ∉ D.rowRight) (hrs : star z ∉ D.rowRight)
    (hc : z ∉ D.column) (hcs : star z ∉ D.column) :
    lensMatrix P D j t k o z = 1+single 1 0 (Beta.z₂ z^(2*(Beta.tuple P j o).g)*firstCoupling D k z) := by
  have hzero (V : Set ℂ) (hz : z ∉ V) (hs : star z ∉ V) (v : ℂ) : signedOpening V v z = 0 := by
    simp only [signedOpening,hz,hs,ite_false]
  simp only [lensMatrix,hzero D.rowLeft hl hls,hzero D.rowRight hr hrs,hzero D.column hc hcs,
    add_zero,Matrix.single_zero,Matrix.mul_one,firstCoupling]

theorem BandDisc.exterior_lensRatio {P : Parameters} {C : Curve P} (D : Lenses) {I : Fin 9}
    (hI : I = 0 ∨ I = 6 ∨ I = 8) {x : ℝ} {X : PrimitiveDisc C I x} (B : BandDisc X (exteriorLenses D I))
    (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ} (hz : z ∈ ball (x : ℂ) B.radius) :
    lensRatio C (exteriorLenses D I) D j t k o z =
      1+single 1 0 (outer C j z 1 1*(Beta.z₂ z^(2*(Beta.tuple P j o).g)*(firstCoupling D k z-exteriorCoupling I k))*(outer C j z 0 0)⁻¹) := by
  have h1 : I ≠ 1 := by rcases hI with rfl | rfl | rfl <;> norm_num
  have h4 : I ≠ 4 := by rcases hI with rfl | rfl | rfl <;> norm_num
  have h7 : I ≠ 7 := by rcases hI with rfl | rfl | rfl <;> norm_num
  have h := B.geometry z hz
  have hs := B.geometry (star z) (star_mem_ball_real hz)
  have hl : z ∉ D.rowLeft := by simpa [exteriorLenses,h1] using h.2.1
  have hls : star z ∉ D.rowLeft := by simpa [exteriorLenses,h1] using hs.2.1
  have hr : z ∉ D.rowRight := by simpa [exteriorLenses,h7] using h.2.2.1
  have hrs : star z ∉ D.rowRight := by simpa [exteriorLenses,h7] using hs.2.2.1
  have hc : z ∉ D.column := by simpa [exteriorLenses,h4] using h.2.2.2
  have hcs : star z ∉ D.column := by simpa [exteriorLenses,h4] using hs.2.2.2
  have hL := lensMatrix_no_openings P D j t k o z hl hls hr hrs hc hcs
  have hE : lensMatrix P (exteriorLenses D I) j t k o z =
      1+single 1 0 (Beta.z₂ z^(2*(Beta.tuple P j o).g)*exteriorCoupling I k) := by
    rw [lensMatrix_no_openings P (exteriorLenses D I) j t k o z hl hls hr hrs hc hcs]
    by_cases hi : I = 0 <;> simp [firstCoupling,exteriorLenses,exteriorCoupling,hi]
  unfold lensRatio
  rw [hE,hL]
  have he : Beta.z₂ z^(2*(Beta.tuple P j o).g)*firstCoupling D k z-
      Beta.z₂ z^(2*(Beta.tuple P j o).g)*exteriorCoupling I k =
      Beta.z₂ z^(2*(Beta.tuple P j o).g)*(firstCoupling D k z-exteriorCoupling I k) := by ring
  calc
    _ = outer C j z*((1+single 1 0 (Beta.z₂ z^(2*(Beta.tuple P j o).g)*exteriorCoupling I k))⁻¹*
        (1+single 1 0 (Beta.z₂ z^(2*(Beta.tuple P j o).g)*firstCoupling D k z)))*(outer C j z)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [firstLens_quotient,he,outer_elementary_conjugation]

theorem BandDisc.exterior_lensRatio_norm {P : Parameters} {C : Curve P} (D : Lenses) {I : Fin 9}
    (hI : I = 0 ∨ I = 6 ∨ I = 8) {x : ℝ} {X : PrimitiveDisc C I x} (B : BandDisc X (exteriorLenses D I))
    (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ} (hz : z ∈ ball (x : ℂ) B.radius) :
    ‖lensRatio C (exteriorLenses D I) D j t k o z-1‖ ≤
      4*‖firstFactor C j o z‖*‖firstCoupling D k z-exteriorCoupling I k‖ := by
  rw [B.exterior_lensRatio D hI j t k o hz]
  simp only [add_sub_cancel_left]
  have h := Seams.norm_single_le 1 0 (outer C j z 1 1*(Beta.z₂ z^(2*(Beta.tuple P j o).g)*(firstCoupling D k z-exteriorCoupling I k))*(outer C j z 0 0)⁻¹)
  rw [first_outer_coefficient_norm] at h
  simpa only [mul_assoc] using h

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

