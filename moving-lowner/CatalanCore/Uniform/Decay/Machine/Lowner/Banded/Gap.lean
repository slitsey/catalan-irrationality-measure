module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Arc
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded
open MeasureTheory Set
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes

/-- The actual combined positive real density, including the node carrier,
reduces the gap integral without assuming any integrated field identity. -/
 theorem gap_from_decomposition {σ κ arc : Measure ℂ} {G : ℂ → ℝ}
    {U phase : ℝ → ℝ} (gaps : List Piece) (bands : List Energy.BandBlock)
    (hc : Continuous (fun x : ℝ => G x)) (hp : Measurable phase)
    (hcombo : σ+κ=arc+pieceMeasure gaps+bandsMeasure phase bands)
    (ha : ∀ᵐ z ∂arc, G z=0)
    (hg : ∀ B ∈ gaps, 0 ≤ B.w ∧ B.lo ≤ B.hi)
    (hb : ∀ B ∈ bands, B.lo ≤ B.hi ∧ ContinuousOn phase (Icc B.lo B.hi) ∧
      ∀ x ∈ Icc B.lo B.hi, 0 ≤ B.base-phase x)
    (hGg : ∀ B ∈ gaps, ∀ x ∈ uIcc B.lo B.hi, G x = -2*U x)
    (hGb : ∀ B ∈ bands, ∀ x ∈ uIcc B.lo B.hi, G x = -2*U x) :
    -1/2*Energy.gapIntegral σ κ G =
      ((gaps.map Energy.toRealBlock).map (Energy.blockIntegral U)).sum+
      (bands.map (Energy.bandIntegral U phase)).sum := by
  have hia : Integrable G arc := (integrable_zero ℂ ℝ arc).congr (Filter.EventuallyEq.symm ha)
  have hig := Energy.integrable_piece_list hc gaps (fun B hB => (hg B hB).2)
  have hib := integrable_bands hc hp bands hb
  have hic : Integrable G (σ+κ) := by
    rw [hcombo]
    exact (hia.add_measure hig).add_measure hib
  have hza : (∫ z, G z ∂arc)=0 := integral_eq_zero_of_ae ha
  rw [Energy.gapIntegral,←integral_add_measure hic.left_of_add_measure hic.right_of_add_measure,
    hcombo,integral_add_measure (hia.add_measure hig) hib,integral_add_measure hia hig,
    hza,zero_add,Energy.integral_piece_list hc gaps hg,integral_bands hc hp bands hb]
  have hgap : (gaps.map fun B => B.w*(∫ x in B.lo..B.hi, G x)).sum =
      -2*((gaps.map Energy.toRealBlock).map (Energy.blockIntegral U)).sum := by
    rw [←List.sum_map_mul_left,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro B hB
    have he : (∫ x in B.lo..B.hi, G x) = -2*(∫ x in B.lo..B.hi, U x) := by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      exact hGg B hB
    rw [he]
    dsimp [Energy.blockIntegral,Energy.toRealBlock]
    ring
  have hband : (bands.map fun B => ∫ x in B.lo..B.hi, G x*(B.base-phase x)).sum =
      -2*(bands.map (Energy.bandIntegral U phase)).sum := by
    rw [←List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro B hB
    unfold Energy.bandIntegral
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    change G x*(B.base-phase x) = -2*(U x*(B.base-phase x))
    rw [hGb B hB x hx]
    ring
  rw [hgap,hband]
  ring
#print axioms gap_from_decomposition
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded
