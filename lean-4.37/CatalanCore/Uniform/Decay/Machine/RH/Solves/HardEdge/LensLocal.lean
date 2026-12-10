module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ChartDomain
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RootReflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ReflectionMatrices

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open ContourProof
open scoped Classical

theorem CurveData.other_openings_absent {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) {z : ℂ} (hz : z ∈ X.domain) :
    z ∉ D.rowRight ∧ star z ∉ D.rowRight ∧ z ∉ D.column ∧ star z ∉ D.column := by
  have h := Set.disjoint_left.mp X.no_other_openings (X.domain_subset hz)
  have hs := Set.disjoint_left.mp X.no_other_openings (X.domain_subset (X.domain_reflected hz))
  exact ⟨fun hh => h (Or.inl (subset_closure hh)),
    fun hh => hs (Or.inl (subset_closure hh)),
    fun hh => h (Or.inr (subset_closure hh)), fun hh => hs (Or.inr (subset_closure hh))⟩

theorem CurveData.lensMatrix_local {P : Parameters} {C : Curve P} {D : Lenses} {δ : ℝ}
    (X : CurveData C D) (hD : D.Adapted C δ) (j : ℕ) (t k : ℂ) (o : Offset P)
    {z : ℂ} (hz : z ∈ X.domain) :
    lensMatrix P D j t k o z =
      (1 + Matrix.single 1 0 (Beta.z₂ z ^ (2 * (Beta.tuple P j o).g))) *
        (1 + Matrix.single 2 0 (signedOpening D.rowLeft (rawRowWeight (Beta.tuple P j o) t false z) z)) := by
  obtain ⟨hr, hsr, hc, hsc⟩ := X.other_openings_absent hz
  change (starRingEnd ℂ) z ∉ D.rowRight at hsr
  change (starRingEnd ℂ) z ∉ D.column at hsc
  simp [lensMatrix, signedOpening, X.in_left (X.domain_subset hz), hr, hsr, hc, hsc]

theorem CurveData.lensMatrix_upper {P : Parameters} {C : Curve P} {D : Lenses} {δ : ℝ}
    (X : CurveData C D) (hD : D.Adapted C δ) (j : ℕ) (t k : ℂ) (o : Offset P)
    {z : ℂ} (hz : z ∈ X.domain) (him : 0 < z.im) :
    lensMatrix P D j t k o z =
      (1 + Matrix.single 1 0 (Beta.z₂ z ^ (2 * (Beta.tuple P j o).g))) *
        (1 + Matrix.single 2 0 (if z ∈ D.rowLeft then -(rawRowWeight (Beta.tuple P j o) t false z)⁻¹ else 0)) := by
  rw [X.lensMatrix_local hD j t k o hz]
  have hs : star z ∉ D.rowLeft := by
    intro hh
    have h := hD.rowLeft_upper hh
    have hh' : 0 < -z.im := by simpa [Complex.star_def] using h
    linarith
  simp only [signedOpening, hs, if_false]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

