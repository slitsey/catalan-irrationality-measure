module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PlacedBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.GaugeParameters

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem endpointCentre_mem_marked {P : Parameters} (C : Curve P) (k : Fin 6) :
    (endpointCentre C k : ℂ) ∈ marked C := by
  fin_cases k <;> simp [endpointCentre,marked]

theorem EndDisc.model_bounded {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (D : EndDisc E) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ ball (endpointCentre C k : ℂ) D.radius \ marked C) :
    ∃ B > (0 : ℝ), ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity z, z ∈ K → z.im ≠ 0 →
      ‖physicalModel P k E.f κ t o parity z‖ ≤ B ∧
        ‖(physicalModel P k E.f κ t o parity z)⁻¹‖ ≤ B := by
  have hf : ContinuousOn E.f K :=
    fun z hz => (D.phases z (hKU hz).1).f_analytic.continuousAt.continuousWithinAt
  have hf0 : ∀ z ∈ K, E.f z ≠ 0 := by
    intro z hz
    apply (D.phases z (hKU hz).1).f_nonzero
    intro he
    exact (hKU hz).2 (he.symm ▸ endpointCentre_mem_marked C k)
  obtain ⟨R,hR,hcore⟩ := compact_modelCore_bounds hK hf hf0
  have hs : ∀ z ∈ K, ScalarPoint P k z := fun z hz => D.scalars z (hKU hz).1
  obtain ⟨S,hS,hgauges⟩ := physicalGauge_bounds hK hs
  let B := 1+placeNorm (sheetPlacement k)*(R*S+S)
  have hB : 0 < B := by
    have hn := mul_nonneg (placeNorm_nonneg (sheetPlacement k)) (add_nonneg (mul_nonneg hR hS.le) hS.le)
    dsimp [B]
    linarith
  refine ⟨B,hB,?_⟩
  intro κ t hκ ht o parity z hz _
  have hκ0 : κ ≠ 0 := by intro h; simp [h] at hκ
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hu := hgauges o parity 0 (κ,t) ⟨hκ,ht⟩ z hz
  have hl := hgauges o parity 1 (κ,t) ⟨hκ,ht⟩ z hz
  have hbu := hgauges o parity 2 (κ,t) ⟨hκ,ht⟩ z hz
  have hbl := hgauges o parity 3 (κ,t) ⟨hκ,ht⟩ z hz
  obtain ⟨hU,hL⟩ := endpoint_gauge_unit k hκ0 ((hs z hz).actual_weight o parity ht0).2
    ((hs z hz).offset_weight o 0).2 ((hs z hz).offset_weight o 1).2
  obtain ⟨hBU,hBL⟩ := spectator_unit k hκ0
  have hQU := modelCore_unit (hf0 z hz)
  have hfinish (A : Mat) (h : ‖A‖ ≤ placeNorm (sheetPlacement k)*(R*S+S) ∧
      ‖A⁻¹‖ ≤ placeNorm (sheetPlacement k)*(R*S+S)) : ‖A‖ ≤ B ∧ ‖A⁻¹‖ ≤ B :=
    ⟨h.1.trans (by dsimp [B]; linarith),h.2.trans (by dsimp [B]; linarith)⟩
  unfold physicalModel modelAt
  split_ifs
  · apply hfinish
    exact place_product_bounds (sheetPlacement k) hR hS.le hQU hU hBU
      (hcore z hz).1 (hcore z hz).2 hu.1 hu.2 hbu.1 hbu.2
  · apply hfinish
    exact place_product_bounds (sheetPlacement k) hR hS.le hQU hL hBL
      (hcore z hz).1 (hcore z hz).2 hl.1 hl.2 hbl.1 hbl.2

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

