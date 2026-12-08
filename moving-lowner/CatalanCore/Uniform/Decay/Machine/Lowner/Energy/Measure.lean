module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Frozen
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Blocks
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open MeasureTheory Set
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class

theorem integrable_interval_piece {f : ℂ → ℝ} (hf : Continuous (fun x : ℝ => f x))
    (p : Piece) (hp : p.lo ≤ p.hi) : Integrable f (intervalPieceMeasure p) := by
  unfold intervalPieceMeasure
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding.integrable_map_iff.2
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mp (hf.intervalIntegrable _ _)

theorem integrable_piece_list {f : ℂ → ℝ} (hf : Continuous (fun x : ℝ => f x))
    (ps : List Piece) (hp : ∀ p ∈ ps, p.lo ≤ p.hi) : Integrable f (pieceMeasure ps) := by
  induction ps with
  | nil => simp [pieceMeasure]
  | cons p ps ih =>
    exact (integrable_interval_piece hf p (hp p (by simp))).add_measure
      (ih fun q hq => hp q (List.mem_cons_of_mem _ hq))

theorem integral_piece_list {f : ℂ → ℝ} (hf : Continuous (fun x : ℝ => f x))
    (ps : List Piece) (hp : ∀ p ∈ ps, 0 ≤ p.w ∧ p.lo ≤ p.hi) :
    (∫ z, f z ∂pieceMeasure ps) =
      (ps.map fun p => p.w * ∫ x in p.lo..p.hi, f x).sum := by
  induction ps with
  | nil => simp [pieceMeasure]
  | cons p ps ih =>
    have ht : ∀ q ∈ ps, 0 ≤ q.w ∧ q.lo ≤ q.hi := fun q hq => hp q (by simp [hq])
    have hh := hp p (by simp)
    rw [pieceMeasure, integral_add_measure (integrable_interval_piece hf p hh.2)
      (integrable_piece_list hf ps fun q hq => (ht q hq).2), ih ht]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    rw [intervalPieceMeasure, integral_smul_measure, ENNReal.toReal_ofReal hh.1, smul_eq_mul,
      Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding.integral_map,
      ← intervalIntegral.integral_of_le hh.2]

def toRealBlock (p : Piece) : RealBlock := ⟨p.lo,p.hi,p.w⟩

/-- The support decomposition, rather than an integrated energy equation,
reduces the gap integral to the actual real charge densities. -/
theorem gap_real_blocks {σ κ arc : Measure ℂ} {G : ℂ → ℝ} {U : ℝ → ℝ}
    {s n : List Piece}
    (hs : σ = arc + pieceMeasure s) (hn : κ = pieceMeasure n)
    (ha : ∀ᵐ z ∂arc, G z = 0)
    (hG : ∀ x : ℝ, G x = -2 * U x) (hU : Continuous U)
    (hsv : ∀ p ∈ s, 0 ≤ p.w ∧ p.lo ≤ p.hi)
    (hnv : ∀ p ∈ n, 0 ≤ p.w ∧ p.lo ≤ p.hi) :
    -1/2 * gapIntegral σ κ G =
      ((s ++ n).map fun p => blockIntegral U (toRealBlock p)).sum := by
  have hc : Continuous (fun x : ℝ => G x) := by
    simp_rw [hG]
    exact continuous_const.mul hU
  have hai : Integrable G arc := (integrable_zero ℂ ℝ arc).congr (Filter.EventuallyEq.symm ha)
  have haz : (∫ z, G z ∂arc) = 0 := integral_eq_zero_of_ae ha
  rw [gapIntegral, hs, hn, integral_add_measure hai
    (integrable_piece_list hc s fun p hp => (hsv p hp).2), haz, zero_add,
    integral_piece_list hc s hsv, integral_piece_list hc n hnv]
  simp_rw [hG, intervalIntegral.integral_const_mul]
  simp only [List.map_append, List.sum_append]
  have he (ps : List Piece) :
      (ps.map fun p => p.w * (-2 * ∫ x in p.lo..p.hi, U x)).sum =
      -2 * (ps.map fun p => blockIntegral U (toRealBlock p)).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun p _ => by
      dsimp [blockIntegral,toRealBlock]; ring)
  rw [he s, he n]
  ring

/-- Support-local form: the physical sheet may change outside these real
blocks, so equality with the raw real primitive is only required here. -/
theorem gap_real_blocks_on {σ κ arc : Measure ℂ} {G : ℂ → ℝ} {U : ℝ → ℝ}
    {s n : List Piece}
    (hs : σ = arc + pieceMeasure s) (hn : κ = pieceMeasure n)
    (ha : ∀ᵐ z ∂arc, G z = 0) (hc : Continuous (fun x : ℝ => G x))
    (hG : ∀ p ∈ s++n, ∀ x ∈ uIcc p.lo p.hi, G x = -2 * U x)
    (hsv : ∀ p ∈ s, 0 ≤ p.w ∧ p.lo ≤ p.hi)
    (hnv : ∀ p ∈ n, 0 ≤ p.w ∧ p.lo ≤ p.hi) :
    -1/2 * gapIntegral σ κ G =
      ((s ++ n).map fun p => blockIntegral U (toRealBlock p)).sum := by
  have hai : Integrable G arc := (integrable_zero ℂ ℝ arc).congr (Filter.EventuallyEq.symm ha)
  have haz : (∫ z, G z ∂arc) = 0 := integral_eq_zero_of_ae ha
  rw [gapIntegral, hs, hn, integral_add_measure hai
    (integrable_piece_list hc s fun p hp => (hsv p hp).2), haz, zero_add,
    integral_piece_list hc s hsv, integral_piece_list hc n hnv]
  simp only [List.map_append,List.sum_append]
  have he (ps : List Piece) (hps : ∀ p ∈ ps, p ∈ s++n) :
      (ps.map fun p => p.w * ∫ x in p.lo..p.hi, G x).sum =
      -2 * (ps.map fun p => blockIntegral U (toRealBlock p)).sum := by
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hi : (∫ x in p.lo..p.hi, G x) = -2 * ∫ x in p.lo..p.hi, U x := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      exact hG p (hps p hp)
    rw [hi]
    dsimp [blockIntegral,toRealBlock]
    ring
  rw [he s (fun p hp => List.mem_append_left _ hp),he n (fun p hp => List.mem_append_right _ hp)]
  ring

#print axioms gap_real_blocks
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy

