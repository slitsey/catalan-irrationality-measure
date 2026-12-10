module
public import CatalanCore.Uniform.Decay.Class.ClassDCarrier
public import CatalanCore.Uniform.Decay.Machine.EP
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open MeasureTheory Set
open CatalanLambda.Decay (elog)
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanCore.Decay.ComplexEnergy
/- The interval-measure lemmas below expose the private construction in
ClassDCarrier, without the row=column restriction of nodeEnergy_eq. -/
private theorem measurable_elog_right (z : ℂ) : Measurable (elog z) := by
  unfold elog
  fun_prop

private theorem integrable_elog_piece (p : Piece) (z : ℂ) (hp : p.lo ≤ p.hi) :
    Integrable (elog z) (intervalPieceMeasure p) := by
  unfold intervalPieceMeasure
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  rw [integrable_map_measure (measurable_elog_right z).aestronglyMeasurable
    Complex.continuous_ofReal.measurable.aemeasurable]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mp
    (intervalIntegrable_elog z p.lo p.hi)

private theorem integrable_elog_pieces (ps : List Piece) (z : ℂ)
    (hp : ∀ p ∈ ps, p.lo ≤ p.hi) : Integrable (elog z) (pieceMeasure ps) := by
  induction ps with
  | nil => simp [pieceMeasure]
  | cons p ps ih =>
    exact (integrable_elog_piece p z (hp p (by simp))).add_measure
      (ih fun q hq => hp q (List.mem_cons_of_mem _ hq))

private theorem integral_elog_pieces (ps : List Piece) (z : ℂ)
    (hp : ∀ p ∈ ps, 0 ≤ p.w ∧ p.lo ≤ p.hi) :
    (∫ t, elog z t ∂pieceMeasure ps) = ppotC ps z := by
  induction ps with
  | nil => simp [pieceMeasure, ppotC]
  | cons p ps ih =>
    have h := hp p (by simp)
    have ht : ∀ q ∈ ps, 0 ≤ q.w ∧ q.lo ≤ q.hi := fun q hq =>
      hp q (List.mem_cons_of_mem _ hq)
    rw [pieceMeasure, integral_add_measure (integrable_elog_piece p z h.2)
      (integrable_elog_pieces ps z fun q hq => (ht q hq).2), ih ht]
    simp only [ppotC, List.map_cons, List.sum_cons, intervalPieceMeasure,
      integral_smul_measure, ENNReal.toReal_ofReal h.1, smul_eq_mul]
    rw [integral_map Complex.continuous_ofReal.measurable.aemeasurable
      (measurable_elog_right z).aestronglyMeasurable, intervalIntegral.integral_of_le h.2]

private theorem ppotC_ofReal (ps : List Piece) (x : ℝ) :
    ppotC ps (x : ℂ) = ppot ps x := by
  unfold ppotC ppot
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [p.pot_eq_integral, ← intervalIntegral.integral_const_mul]
  apply congrArg (fun f : ℝ → ℝ => ∫ t in p.lo..p.hi, f t)
  funext t
  simp only [elog, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  ring

private theorem continuous_piecePot (p : Piece) : Continuous p.pot := by
  unfold Piece.pot
  exact continuous_const.mul ((continuous_Lam.comp (continuous_id.sub continuous_const)).sub
    (continuous_Lam.comp (continuous_id.sub continuous_const)))

private theorem continuous_ppot (ps : List Piece) : Continuous (ppot ps) := by
  induction ps with
  | nil =>
    change Continuous (fun _ : ℝ => (0 : ℝ))
    exact continuous_const
  | cons p ps ih =>
    change Continuous (fun x => p.pot x + ppot ps x)
    exact (continuous_piecePot p).add ih

private theorem integral_ppot_interval (p : Piece) (ps : List Piece) :
    (∫ x in p.lo..p.hi, ppot ps x) =
      (ps.map fun q => q.w * pairEnergy p.lo p.hi q.lo q.hi).sum := by
  induction ps with
  | nil => simp [ppot]
  | cons q qs ih =>
    have hq := continuous_piecePot q
    have he : (∫ x in p.lo..p.hi, q.pot x) = q.w * pairEnergy p.lo p.hi q.lo q.hi := by
      have hw (x t : ℝ) : -q.w * Real.log |x - t| = q.w * (-Real.log |x - t|) := by ring
      simp_rw [q.pot_eq_integral, hw,
        intervalIntegral.integral_const_mul, pairEnergy_eq_integral]
    change (∫ x in p.lo..p.hi, q.pot x + ppot qs x) = _
    rw [intervalIntegral.integral_add (hq.intervalIntegrable _ _)
      ((continuous_ppot qs).intervalIntegrable _ _), he, ih]
    rfl

private theorem integrable_ppotC_piece (p : Piece) (ps : List Piece) (hp : p.lo ≤ p.hi) :
    Integrable (ppotC ps) (intervalPieceMeasure p) := by
  unfold intervalPieceMeasure
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding.integrable_map_iff.2
  change Integrable (fun x : ℝ => ppotC ps (x : ℂ)) _
  simp_rw [ppotC_ofReal]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mp
    ((continuous_ppot ps).intervalIntegrable _ _)

private theorem integrable_ppotC_pieces (A B : List Piece)
    (ha : ∀ p ∈ A, p.lo ≤ p.hi) : Integrable (ppotC B) (pieceMeasure A) := by
  induction A with
  | nil => simp [pieceMeasure]
  | cons p ps ih =>
    exact (integrable_ppotC_piece p B (ha p (by simp))).add_measure
      (ih fun q hq => ha q (List.mem_cons_of_mem _ hq))

private theorem integral_ppotC_pieces (A B : List Piece)
    (ha : ∀ p ∈ A, 0 ≤ p.w ∧ p.lo ≤ p.hi) :
    (∫ z, ppotC B z ∂pieceMeasure A) = mutE A B := by
  induction A with
  | nil => simp [pieceMeasure, mutE]
  | cons p ps ih =>
    have hp := ha p (by simp)
    have hps (q : Piece) (hq : q ∈ ps) : 0 ≤ q.w ∧ q.lo ≤ q.hi :=
      ha q (List.mem_cons_of_mem _ hq)
    rw [pieceMeasure, integral_add_measure (integrable_ppotC_piece p B hp.2)
      (integrable_ppotC_pieces ps B fun q hq => (hps q hq).2), ih hps,
      mutE_cons_left]
    congr 1
    rw [intervalPieceMeasure, integral_smul_measure, ENNReal.toReal_ofReal hp.1, smul_eq_mul,
      Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding.integral_map,
      ← intervalIntegral.integral_of_le hp.2]
    simp_rw [ppotC_ofReal]
    rw [integral_ppot_interval, ← List.sum_map_mul_left]
    apply congrArg List.sum
    exact List.map_congr_left fun q _ => by simp [pairInteraction, mul_assoc]

theorem energyC_pieceMeasure (ps : List Piece)
    (hp : ∀ p ∈ ps, 0 ≤ p.w ∧ p.lo ≤ p.hi) :
    energyC (pieceMeasure ps) = -selfEnergy ps := by
  have he (z : ℂ) : potC (pieceMeasure ps) z = -ppotC ps z := by
    have hm := integral_elog_pieces ps z hp
    unfold elog at hm
    rw [integral_neg] at hm
    simpa [potC] using congrArg Neg.neg hm
  unfold energyC selfEnergy
  simp_rw [he]
  rw [integral_neg, integral_ppotC_pieces ps ps hp]


noncomputable def carrierPieces (ν : PiecewiseMeasure) (pt : ℕ → ℝ) : List Piece :=
  ν.map fun p => {w := -(p.dens : ℝ), lo := p.lo.val pt, hi := p.hi.val pt}

noncomputable def frozenCarrier (ν : PiecewiseMeasure) (pt : ℕ → ℝ) : Measure ℂ :=
  pieceMeasure (carrierPieces ν pt)

theorem frozen_energy_self (ν : PiecewiseMeasure) (pt : ℕ → ℝ) :
    ν.energy pt = selfEnergy (carrierPieces ν pt) := by
  unfold PiecewiseMeasure.energy selfEnergy mutE carrierPieces
  simp only [List.map_map, Function.comp_apply]
  congr 1
  apply List.map_congr_left
  intro p _
  congr 1
  apply List.map_congr_left
  intro q _
  simp only [pairInteraction]
  rw [pairEnergy_eq_integral]
  dsimp only [Function.comp_apply]
  ring

theorem frozen_energy (ν : PiecewiseMeasure) (pt : ℕ → ℝ)
    (h : ∀ p ∈ ν, p.dens ≤ 0 ∧ p.lo.val pt ≤ p.hi.val pt) :
    ν.energy pt = -energyC (frozenCarrier ν pt) := by
  rw [frozen_energy_self]
  have hp : ∀ p ∈ carrierPieces ν pt, 0 ≤ p.w ∧ p.lo ≤ p.hi := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨neg_nonneg.mpr (by exact_mod_cast (h q hq).1), (h q hq).2⟩
  rw [frozenCarrier, energyC_pieceMeasure _ hp, neg_neg]

#print axioms frozen_energy
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy
