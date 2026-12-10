module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.BandActual
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.BandGerm
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.WeightDisc
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

structure BandDisc {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) (D : Lenses) where
  coupling : ℂ → ℂ
  radius : ℝ
  radius_pos : 0 < radius
  subset_primitives : ball (x : ℂ) radius ⊆ X.domain
  root_sums : ∀ z ∈ ball (x : ℂ) radius, z+X.root z ≠ 0 ∧ z+X.lowerRoot z ≠ 0
  geometry : ∀ z ∈ ball (x : ℂ) radius,
    (∀ k, coupling k = if z ∈ D.left then 1 else if z ∈ D.right then k else 0) ∧
    (z ∈ D.rowLeft ↔ 0 < z.im ∧ I = 1) ∧
    (z ∈ D.rowRight ↔ 0 < z.im ∧ I = 7) ∧ (z ∈ D.column ↔ 0 < z.im ∧ I = 4)
  weights : ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity a z, z ∈ ball (x : ℂ) radius →
    AnalyticAt ℂ (Solves.weights P o parity κ t I a) z ∧ Solves.weights P o parity κ t I a z ≠ 0
  regular : (-1 : ℂ) ∉ ball (x : ℂ) radius ∧ (0 : ℂ) ∉ ball (x : ℂ) radius ∧ (1 : ℂ) ∉ ball (x : ℂ) radius
  raw_analytic : ∀ p : Beta.Tuple, ∀ t k : ℂ, AnalyticOnNhd ℂ (Beta.jump p t k x) (ball (x : ℂ) radius)
  raw_stable : ∀ p : Beta.Tuple, ∀ t k : ℂ, ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) radius →
    ∀ w : ℂ, Beta.jump p t k y w = Beta.jump p t k x w

theorem disc_of_lens_geometry {P : Parameters} (C : Curve P) (D : Lenses) (ρ : ℂ → ℂ)
    {I : Fin 9} {x : ℝ} (hx : x ∈ C.interval I) (hxmark : (x : ℂ) ∉ marked C)
    (rB : ℝ) (hrB : 0 < rB)
    (hgeo : ∀ z ∈ ball (x : ℂ) rB,
      (∀ k, ρ k = if z ∈ D.left then 1 else if z ∈ D.right then k else 0) ∧
      (z ∈ D.rowLeft ↔ 0 < z.im ∧ I = 1) ∧
      (z ∈ D.rowRight ↔ 0 < z.im ∧ I = 7) ∧ (z ∈ D.column ↔ 0 < z.im ∧ I = 4)) :
    ∃ X : PrimitiveDisc C I x, Nonempty (BandDisc X D) := by
  have hm : x ≠ -1 := by intro h; exact hxmark (by simp [marked,h])
  have h0 : x ≠ 0 := by intro h; exact hxmark (by simp [marked,h])
  have h1 : x ≠ 1 := by intro h; exact hxmark (by simp [marked,h])
  obtain ⟨X⟩ := primitive_disc C hx hxmark hm h0 h1
  obtain ⟨rR,hrR,hRX,hRQ⟩ := X.root_sum_neighborhood
  obtain ⟨rJ,hrJ,hreg,hraw⟩ := SimpleEnd.common_raw_jump_disc hm h0 h1
  obtain ⟨V,hxV,hV,hVi,hw⟩ := weight_germs_neighborhood C hx
  have hn : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ ball (x : ℂ) rR ∧ z ∈ ball (x : ℂ) rB ∧
      z ∈ ball (x : ℂ) rJ ∧ z ∈ V := by
    filter_upwards [ball_mem_nhds (x : ℂ) hrR,ball_mem_nhds (x : ℂ) hrB,
      ball_mem_nhds (x : ℂ) hrJ,hV.mem_nhds hxV] with z hR hB hJ hV
    exact ⟨hR,hB,hJ,hV⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨X,⟨{
    coupling := ρ
    radius := r, radius_pos := hr
    subset_primitives := fun z hz => hRX (hs hz).1
    root_sums := fun z hz => hRQ z (hs hz).1
    geometry := fun z hz => hgeo z (hs hz).2.1
    weights := fun κ t hκ ht o parity a z hz => hw κ t hκ ht o parity a z (hs hz).2.2.2
    regular := ⟨fun hz => hreg.1 (hs hz).2.2.1,fun hz => hreg.2.1 (hs hz).2.2.1,fun hz => hreg.2.2 (hs hz).2.2.1⟩
    raw_analytic := fun p t k z hz => (hraw p t k).1 z (hs hz).2.2.1
    raw_stable := fun p t k y hy w => (hraw p t k).2 y (hs hy).2.2.1 w }⟩⟩

theorem band_disc {P : Parameters} (C : Curve P) {δ : ℝ} (D : Lenses) (hD : D.Adapted C δ)
    {I : Fin 9} (hI : I = 1 ∨ I = 4 ∨ I = 7) {x : ℝ} (hx : x ∈ C.interval I)
    (hxmark : (x : ℂ) ∉ marked C) : ∃ X : PrimitiveDisc C I x, Nonempty (BandDisc X D) := by
  obtain ⟨rB,hrB,hgeo⟩ := band_neighborhood C D hD hI hx
  exact disc_of_lens_geometry C D (bandCoupling I) hx hxmark rB hrB hgeo
end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof


