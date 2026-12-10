module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Harmonic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux

open Set Filter MeasureTheory
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanCore.Decay.ComplexEnergy
open BallArcAux

theorem interval_piece_ball (p : Piece) (hw : 0 ≤ p.w) :
    BallMajA (intervalPieceMeasure p) (1+|p.lo|+|p.hi|) (p.w*2) 1 := by
  have h := smul (real_interval_ballMajA p.lo p.hi) p.w hw
  simpa only [intervalPieceMeasure, restrict_Ioc_eq_restrict_Icc] using h

theorem list_piece_ball (ps : List Piece) (hw : ∀ p ∈ ps, 0 ≤ p.w) :
    ∃ b A : ℝ, BallMajA (pieceMeasure ps) b A 1 := by
  induction ps with
  | nil => exact ⟨1, 0, BallArcAux.zero 1 1 (by norm_num) (by norm_num)⟩
  | cons p ps ih =>
    obtain ⟨b, A, hb⟩ := ih (fun q hq => hw q (by simp [hq]))
    have hp := interval_piece_ball p (hw p (by simp))
    exact ⟨max b (1+|p.lo|+|p.hi|), p.w*2+A,
      BallArcAux.add (enlarge hp (le_max_right _ _) le_rfl) (enlarge hb (le_max_left _ _) le_rfl)⟩

theorem finite_of_ball {μ : Measure ℂ} {b A α : ℝ} (h : BallMajA μ b A α) : IsFiniteMeasure μ :=
  ⟨lt_of_le_of_lt (mass_le h) ENNReal.ofReal_lt_top⟩

theorem interval_piece_mass (p : Piece) (hw : 0 ≤ p.w) (hp : p.lo ≤ p.hi) :
    (intervalPieceMeasure p).real univ = p.w*(p.hi-p.lo) := by
  simp [Measure.real, intervalPieceMeasure, Measure.map_apply Complex.continuous_ofReal.measurable MeasurableSet.univ,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hw, ENNReal.toReal_ofReal (sub_nonneg.mpr hp)]

theorem list_piece_mass (ps : List Piece) (hv : ∀ p ∈ ps, 0 ≤ p.w ∧ p.lo ≤ p.hi) :
    (pieceMeasure ps).real univ = pmass ps := by
  induction ps with
  | nil => simp [pieceMeasure, Measure.real, pmass]
  | cons p ps ih =>
    have hp := hv p (by simp)
    have htail : ∀ q ∈ ps, 0 ≤ q.w ∧ q.lo ≤ q.hi := fun q hq => hv q (by simp [hq])
    obtain ⟨b,A,hb⟩ := list_piece_ball ps (fun q hq => (htail q hq).1)
    haveI := finite_of_ball hb
    haveI := finite_of_ball (interval_piece_ball p hp.1)
    have he : (intervalPieceMeasure p+pieceMeasure ps).real univ =
        (intervalPieceMeasure p).real univ+(pieceMeasure ps).real univ := by
      simp only [Measure.real, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rw [pieceMeasure, he, interval_piece_mass p hp.1 hp.2, ih htail]
    rfl

theorem list_piece_real (ps : List Piece) : ∀ᵐ z ∂pieceMeasure ps, z.im = 0 := by
  have hz : pieceMeasure ps {z : ℂ | z.im ≠ 0} = 0 := by
    induction ps with
    | nil => simp [pieceMeasure]
    | cons p ps ih =>
      have hm : MeasurableSet {z : ℂ | z.im ≠ 0} := (isOpen_ne_fun Complex.continuous_im continuous_const).measurableSet
      simp only [pieceMeasure, Measure.add_apply, ih, add_zero, intervalPieceMeasure,
        Measure.smul_apply, Measure.map_apply Complex.continuous_ofReal.measurable hm]
      simp
  simpa only [mem_setOf_eq, not_not] using measure_eq_zero_iff_ae_notMem.mp hz

theorem collection_valid (B : BlockCollection) (p : Piece) (hp : p ∈ B.pieces) :
    0 ≤ p.w ∧ p.lo ≤ p.hi := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨by unfold PeriodicBlock.piece; positivity,
    by change ((B.block j).u : ℝ) ≤ (B.block j).v; exact_mod_cast (B.block j).huv.le⟩

theorem nodes_ball (D : ClassDRationalDesign) : ∃ b A : ℝ, BallMajA D.nodeMeasure b A 1 := by
  have hv (ps : List Piece) (h : ps = D.blocks.rowPieces ∨ ps = D.blocks.colPieces) : ∀ p ∈ ps, 0 ≤ p.w := by
    rcases h with rfl | rfl <;> intro p hp <;> rcases List.mem_append.mp hp with hp | hp
    · exact (collection_valid _ p hp).1
    · exact (collection_valid _ p hp).1
    · exact (collection_valid _ p hp).1
    · exact (collection_valid _ p hp).1
  obtain ⟨b, A, hb⟩ := list_piece_ball _ (hv _ (Or.inl rfl))
  obtain ⟨c, B, hc⟩ := list_piece_ball _ (hv _ (Or.inr rfl))
  have hsum := BallArcAux.add (enlarge hb (le_max_left b c) le_rfl) (enlarge hc (le_max_right b c) le_rfl)
  exact ⟨max b c, (1/2)*(A+B), by simpa only [ClassDRationalDesign.nodeMeasure] using smul hsum (1/2) (by norm_num)⟩

theorem nodes_mass (D : ClassDRationalDesign) : D.nodeMeasure.real univ = (D.blocks.totalMass : ℝ) := by
  have hv (ps : List Piece) (h : ps = D.blocks.rowPieces ∨ ps = D.blocks.colPieces) :
      ∀ p ∈ ps, 0 ≤ p.w ∧ p.lo ≤ p.hi := by
    rcases h with rfl | rfl <;> intro p hp <;> rcases List.mem_append.mp hp with hp | hp
    · exact collection_valid _ p hp
    · exact collection_valid _ p hp
    · exact collection_valid _ p hp
    · exact collection_valid _ p hp
  have hr := list_piece_mass _ (hv _ (Or.inl rfl))
  have hc := list_piece_mass _ (hv _ (Or.inr rfl))
  obtain ⟨b, A, hb⟩ := list_piece_ball _ (fun p hp => (hv _ (Or.inl rfl) p hp).1)
  obtain ⟨c, B, hcB⟩ := list_piece_ball _ (fun p hp => (hv _ (Or.inr rfl) p hp).1)
  haveI := finite_of_ball hb
  haveI := finite_of_ball hcB
  simp only [ClassDRationalDesign.nodeMeasure, Measure.real, Measure.smul_apply, smul_eq_mul,
    Measure.add_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/2),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change (1/2 : ℝ)*((pieceMeasure D.blocks.rowPieces).real univ+(pieceMeasure D.blocks.colPieces).real univ) = _
  rw [hr, hc, D.blocks.pmass_rowPieces, D.blocks.pmass_colPieces]
  ring

theorem nodes_real (D : ClassDRationalDesign) : ∀ᵐ z ∂D.nodeMeasure, z.im = 0 := by
  have h : ∀ᵐ z ∂(pieceMeasure D.blocks.rowPieces+pieceMeasure D.blocks.colPieces), z.im = 0 :=
    ae_add_measure_iff.mpr ⟨list_piece_real D.blocks.rowPieces, list_piece_real D.blocks.colPieces⟩
  change ∀ᵐ z ∂ENNReal.ofReal (1/2 : ℝ) • (pieceMeasure D.blocks.rowPieces+pieceMeasure D.blocks.colPieces), z.im = 0
  exact Measure.ae_smul_measure h _

end CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux
