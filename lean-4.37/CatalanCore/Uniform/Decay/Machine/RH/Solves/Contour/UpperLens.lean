module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UpperEntries
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Factors
@[expose] public section
set_option autoImplicit false
open Matrix Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

theorem upper_signedOpening {V : Set ℂ} (hV : V ⊆ {z : ℂ | 0 < z.im}) {z : ℂ} (hz : 0 < z.im) (v : ℂ) :
    signedOpening V v z = if z ∈ V then -v⁻¹ else 0 := by
  have hs : star z ∉ V := by intro hh; have hp := hV hh; simp only [Set.mem_setOf_eq,Complex.star_def,Complex.conj_im] at hp; linarith
  by_cases hm : z ∈ V <;> simp only [signedOpening,hm,hs,ite_true,ite_false]

theorem upper_lens_row_left {P : Parameters} {δ : ℝ} (C : Curve P) (D : Lenses) (hD : D.Adapted C δ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ} (hz : 0 < z.im)
    (hl : z ∈ D.left) (hr : z ∉ D.rowRight) (hb : z ∉ D.column) :
    lensMatrix P D j t k o z = (1+single 1 0 (Beta.z₂ z^(2*(Beta.tuple P j o).g)))*
      (1+single 2 0 (if z ∈ D.rowLeft then -(rawRowWeight (Beta.tuple P j o) t false z)⁻¹ else 0)) := by
  simp [lensMatrix,upper_signedOpening hD.rowLeft_upper hz,upper_signedOpening hD.rowRight_upper hz,
    upper_signedOpening hD.column_upper hz,hl,hr,hb]

theorem upper_lens_row_right {P : Parameters} {δ : ℝ} (C : Curve P) (D : Lenses) (hD : D.Adapted C δ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ} (hz : 0 < z.im)
    (hl : z ∉ D.left) (hr : z ∈ D.right) (hrow : z ∉ D.rowLeft) (hb : z ∉ D.column) :
    lensMatrix P D j t k o z = (1+single 1 0 (Beta.z₂ z^(2*(Beta.tuple P j o).g)*k))*
      (1+single 2 0 (if z ∈ D.rowRight then -(rawRowWeight (Beta.tuple P j o) t true z)⁻¹ else 0)) := by
  simp [lensMatrix,upper_signedOpening hD.rowLeft_upper hz,upper_signedOpening hD.rowRight_upper hz,
    upper_signedOpening hD.column_upper hz,hl,hr,hrow,hb]

theorem upper_lens_column {P : Parameters} {δ : ℝ} (C : Curve P) (D : Lenses) (hD : D.Adapted C δ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ} (hz : 0 < z.im)
    (hl : z ∉ D.left) (hr : z ∉ D.right) (hrowL : z ∉ D.rowLeft) (hrowR : z ∉ D.rowRight) :
    lensMatrix P D j t k o z = 1+single 3 2
      (if z ∈ D.column then -(Seams.columnProduct (Beta.tuple P j o) z)⁻¹ else 0) := by
  simp [lensMatrix,upper_signedOpening hD.rowLeft_upper hz,upper_signedOpening hD.rowRight_upper hz,
    upper_signedOpening hD.column_upper hz,hl,hr,hrowL,hrowR,Seams.columnProduct]

theorem upper_lens_first_left {P : Parameters} {δ : ℝ} (C : Curve P) (D : Lenses) (hD : D.Adapted C δ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ} (hz : 0 < z.im)
    (hr : z ∉ D.right) (hrowL : z ∉ D.rowLeft) (hrowR : z ∉ D.rowRight) (hb : z ∉ D.column) :
    lensMatrix P D j t k o z = 1+single 1 0
      (if z ∈ D.left then Beta.z₂ z^(2*(Beta.tuple P j o).g) else 0) := by
  by_cases hl : z ∈ D.left <;>
    simp [lensMatrix,upper_signedOpening hD.rowLeft_upper hz,upper_signedOpening hD.rowRight_upper hz,
      upper_signedOpening hD.column_upper hz,hl,hr,hrowL,hrowR,hb]

theorem upper_lens_first_right {P : Parameters} {δ : ℝ} (C : Curve P) (D : Lenses) (hD : D.Adapted C δ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ} (hz : 0 < z.im)
    (hl : z ∉ D.left) (hrowL : z ∉ D.rowLeft) (hrowR : z ∉ D.rowRight) (hb : z ∉ D.column) :
    lensMatrix P D j t k o z = 1+single 1 0
      (if z ∈ D.right then Beta.z₂ z^(2*(Beta.tuple P j o).g)*k else 0) := by
  by_cases hr : z ∈ D.right <;>
    simp [lensMatrix,upper_signedOpening hD.rowLeft_upper hz,upper_signedOpening hD.rowRight_upper hz,
      upper_signedOpening hD.column_upper hz,hl,hr,hrowL,hrowR,hb]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

