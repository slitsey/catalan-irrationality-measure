module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.HeightGeometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Measure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.UpperArcBall
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ChainPieces
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex MeasureTheory Metric
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Decay.ComplexEnergy
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open scoped ComplexConjugate

 theorem coverBand_ball {phase : ℝ → ℝ} (B : Energy.BandBlock)
    (hc : ContinuousOn phase (Icc B.lo B.hi)) :
    ∃ b A : ℝ, BallMajA (Banded.bandMeasure phase B) b A 1 := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn (continuousOn_const.sub hc)).isBounded.exists_norm_le
  have hb : ∀ x ∈ Icc B.lo B.hi, B.base-phase x≤max M 0 := by
    intro x hx
    have hh : |B.base-phase x|≤M := by simpa only [Real.norm_eq_abs,Pi.sub_apply] using hM _ ⟨x,hx,rfl⟩
    exact (le_abs_self _).trans (hh.trans (le_max_left _ _))
  have hh := BallArcAux.real_density_ballMajA B.lo B.hi (max M 0) (le_max_right _ _)
    (fun x => (Real.toNNReal (B.base-phase x) : ENNReal)) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      change ENNReal.ofReal (B.base-phase x)≤ENNReal.ofReal (max M 0)
      exact ENNReal.ofReal_le_ofReal (hb x hx))
  refine ⟨1+|B.lo|+|B.hi|,2*max M 0,?_⟩
  simpa only [Banded.bandMeasure,MeasureTheory.restrict_Ioc_eq_restrict_Icc] using hh
 theorem coverBands_ball (phase : ℝ → ℝ) (bs : List Energy.BandBlock)
    (hc : ∀ B ∈ bs, ContinuousOn phase (Icc B.lo B.hi)) :
    ∃ b A : ℝ, BallMajA (Banded.bandsMeasure phase bs) b A 1 := by
  induction bs with
  | nil => exact ⟨1,0,by simpa only [Banded.bandsMeasure] using BallArcAux.zero 1 1 (by norm_num) (by norm_num)⟩
  | cons B bs ih =>
    obtain ⟨b,A,hb⟩ := coverBand_ball B (hc B (by simp))
    obtain ⟨c,C,hd⟩ := ih (fun D hD => hc D (List.mem_cons_of_mem B hD))
    exact ⟨max b c,A+C,BallArcAux.add (BallArcAux.enlarge hb (le_max_left _ _) le_rfl)
      (BallArcAux.enlarge hd (le_max_right _ _) le_rfl)⟩
 theorem coverBand_symmetric (phase : ℝ → ℝ) (B : Energy.BandBlock) :
    (Banded.bandMeasure phase B).map conj=Banded.bandMeasure phase B := by
  rw [Banded.bandMeasure,Measure.map_map Complex.continuous_conj.measurable Complex.continuous_ofReal.measurable]
  congr 1
  funext x
  simp
 theorem coverBands_symmetric (phase : ℝ → ℝ) (bs : List Energy.BandBlock) :
    (Banded.bandsMeasure phase bs).map conj=Banded.bandsMeasure phase bs := by
  induction bs with
  | nil => simp [Banded.bandsMeasure]
  | cons B bs ih => rw [Banded.bandsMeasure,Measure.map_add _ _ Complex.continuous_conj.measurable,coverBand_symmetric,ih]
 theorem coverBand_real (phase : ℝ → ℝ) (B : Energy.BandBlock) :
    ∀ᵐ z ∂Banded.bandMeasure phase B, z.im=0 := by
  unfold Banded.bandMeasure
  apply (ae_map_iff Complex.continuous_ofReal.measurable.aemeasurable
    (isClosed_eq Complex.continuous_im continuous_const).measurableSet).mpr
  exact Filter.Eventually.of_forall (fun x => Complex.ofReal_im x)
 theorem coverBands_real (phase : ℝ → ℝ) (bs : List Energy.BandBlock) :
    ∀ᵐ z ∂Banded.bandsMeasure phase bs, z.im=0 := by
  induction bs with
  | nil => simp [Banded.bandsMeasure]
  | cons B bs ih => exact ae_add_measure_iff.mpr ⟨coverBand_real phase B,ih⟩

noncomputable def coverCharge {ξ η : ℝ} {W : ℂ → ℂ} {endpoint : ℂ}
    (B : BandArc.HeightArc ξ η W endpoint) (gaps : List Piece)
    (phase : ℝ → ℝ) (bands : List Energy.BandBlock) : Measure ℂ :=
  Energy.arcPair B.gamma B.a B.b+pieceMeasure gaps+Banded.bandsMeasure phase bands
 theorem coverCharge_ball {ξ η : ℝ} {W : ℂ → ℂ} {endpoint : ℂ}
    (B : BandArc.HeightArc ξ η W endpoint) (gaps : List Piece)
    (phase : ℝ → ℝ) (bands : List Energy.BandBlock)
    (hgap : ∀ q ∈ gaps, 0≤q.w ∧ q.lo≤q.hi)
    (hc : ∀ C ∈ bands, ContinuousOn phase (Icc C.lo C.hi))
    {K : ℝ} (hchord : ∀ s ∈ Icc B.a B.b, ∀ t ∈ Icc B.a B.b,
      |s-t|≤K*‖B.gamma s-B.gamma t‖) :
    ∃ b A : ℝ, BallMajA (coverCharge B gaps phase bands) b A 1 := by
  obtain ⟨b,A,hb⟩ := upperArc_exists_ball B.gamma_measurable B.gamma_continuous hchord
  obtain ⟨c,C,hpieces⟩ := SolvesAux.list_piece_ball gaps (fun q hq => (hgap q hq).1)
  obtain ⟨d,D,hd⟩ := coverBands_ball phase bands hc
  let R := max (max b c) d
  exact ⟨R,A+A+C+D,BallArcAux.add
    (BallArcAux.add (BallArcAux.enlarge (arcPair_ballMajA hb) ((le_max_left b c).trans (le_max_left _ _)) le_rfl)
      (BallArcAux.enlarge hpieces ((le_max_right b c).trans (le_max_left _ _)) le_rfl))
    (BallArcAux.enlarge hd (le_max_right _ _) le_rfl)⟩
 theorem coverCharge_symmetric {ξ η : ℝ} {W : ℂ → ℂ} {endpoint : ℂ}
    (B : BandArc.HeightArc ξ η W endpoint) (gaps : List Piece)
    (phase : ℝ → ℝ) (bands : List Energy.BandBlock) :
    (coverCharge B gaps phase bands).map conj=coverCharge B gaps phase bands := by
  rw [coverCharge,Measure.map_add _ _ Complex.continuous_conj.measurable,
    Measure.map_add _ _ Complex.continuous_conj.measurable,arcPair_symmetric,pieceMeasure_symmetric,coverBands_symmetric]
 theorem coverCharge_upper_support {ξ η : ℝ} {W : ℂ → ℂ} {endpoint : ℂ}
    (B : BandArc.HeightArc ξ η W endpoint) (gaps : List Piece)
    (phase : ℝ → ℝ) (bands : List Energy.BandBlock) (hstart : (B.gamma B.a).im=0) :
    ∀ z ∈ (coverCharge B gaps phase bands).support, 0<z.im → z ∈ B.gamma '' Icc B.a B.b := by
  have hmu := upperArc_support B.gamma_measurable B.gamma_continuous
  have hupper : ∀ z ∈ B.gamma '' Icc B.a B.b, 0≤z.im := by
    rintro z ⟨t,ht,rfl⟩
    rcases lt_or_eq_of_le ht.1 with hlt|he
    · exact B.nonnegative t ⟨hlt,ht.2⟩
    · rw [←he,hstart]
  have hlower : ((Energy.upperArc B.gamma B.a B.b).map conj).support ⊆ {z : ℂ | z.im≤0} := by
    apply Measure.support_subset_of_isClosed (isClosed_le Complex.continuous_im continuous_const)
    apply (ae_map_iff Complex.continuous_conj.measurable.aemeasurable
      (isClosed_le Complex.continuous_im continuous_const).measurableSet).mpr
    filter_upwards [(Energy.upperArc B.gamma B.a B.b).support_mem_ae] with z hz
    change -z.im≤0
    exact neg_nonpos.mpr (hupper z (hmu hz))
  have hreal : (pieceMeasure gaps+Banded.bandsMeasure phase bands).support ⊆ {z : ℂ | z.im≤0} := by
    apply Measure.support_subset_of_isClosed (isClosed_le Complex.continuous_im continuous_const)
    exact (ae_add_measure_iff.mpr ⟨SolvesAux.list_piece_real gaps,coverBands_real phase bands⟩).mono
      (fun z hz => hz.le)
  intro z hz hi
  change z ∈ (Energy.upperArc B.gamma B.a B.b+
    (Energy.upperArc B.gamma B.a B.b).map conj+pieceMeasure gaps+Banded.bandsMeasure phase bands).support at hz
  rw [add_assoc (Energy.upperArc B.gamma B.a B.b+_),Measure.support_add,Measure.support_add] at hz
  rcases hz with (hz|hz)|hz
  · exact hmu hz
  · exact (not_lt_of_ge (hlower hz) hi).elim
  · exact (not_lt_of_ge (hreal hz) hi).elim
#print axioms coverCharge_upper_support
#print axioms coverCharge_ball
#print axioms coverCharge_symmetric
end CatalanCore.Uniform.Decay.Machine.LownerSheet




