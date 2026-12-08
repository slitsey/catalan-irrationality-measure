module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealIntervalGeometryNumbers
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealCanonicalNodes
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealGapExterior
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex Filter Topology MeasureTheory
open scoped NNReal
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open CatalanCore.Uniform.Decay.Machine.Lowner
 theorem numbersInterval_node_constant {D : ClassDRationalDesign} (n : Numbers D)
    (iv : numbersIntervalSet n) {x y : ℝ} (hx : x∈Ioo iv.val.1 iv.val.2) (hy : y∈Ioo iv.val.1 iv.val.2) :
    Band.nodeDensity n.data.e x=Band.nodeDensity n.data.e y := by
  have hlo (c : ℝ) (hc : c∈Band.densityCuts n.data n.J) : c<x ↔ c<y := by
    rcases numbersInterval_no_cuts n iv c hc with hh|hh
    · exact iff_of_true (hh.trans_lt hx.1) (hh.trans_lt hy.1)
    · exact iff_of_false (not_lt.mpr (hx.2.le.trans hh)) (not_lt.mpr (hy.2.le.trans hh))
  have hhi (c : ℝ) (hc : c∈Band.densityCuts n.data n.J) : x<c ↔ y<c := by
    rcases numbersInterval_no_cuts n iv c hc with hh|hh
    · exact iff_of_false (not_lt.mpr (hh.trans hx.1.le)) (not_lt.mpr (hh.trans hy.1.le))
    · exact iff_of_true (hx.2.trans_le hh) (hy.2.trans_le hh)
  simp only [Band.nodeDensity,hlo 0 (by simp [Band.densityCuts]),hlo 1 (by simp [Band.densityCuts]),
    hhi 1 (by simp [Band.densityCuts]),hhi n.data.e (by simp [Band.densityCuts])]
 theorem numbersInterval_hit_unique {D : ClassDRationalDesign} (n : Numbers D)
    (iv jv : numbersIntervalSet n) {x : ℝ} (hi : x∈Ioo iv.val.1 iv.val.2) (hj : x∈Ioo jv.val.1 jv.val.2) : iv=jv := by
  apply Subtype.ext
  exact NumbersAux.adjacent_pair_unique (Band.densityCuts n.data n.J) (numbersInterval_ends n iv)
    (numbersInterval_ends n jv) hi hj (numbersInterval_no_cuts n iv) (numbersInterval_no_cuts n jv)
 theorem numbersInterval_node_hit {D : ClassDRationalDesign} (n : Numbers D) {x : ℝ}
    (hn : Band.nodeDensity n.data.e x≠0) (hc : x∉Band.densityCuts n.data n.J) :
    ∃ iv : numbersIntervalSet n,x∈Ioo iv.val.1 iv.val.2 := by
  classical
  by_cases hb : ∃ iv∈n.intervals,x∈Ioo iv.1 iv.2
  · obtain ⟨iv,hi,hx⟩ := hb
    exact ⟨⟨iv,(numbersInterval_mem n).mpr (Or.inr hi)⟩,hx⟩
  · have hout : ∀ iv∈n.intervals,x∉Ioo iv.1 iv.2 := by intro iv hi hx; exact hb ⟨iv,hi,hx⟩
    rcases nodeDensity_ne_zero_cases hn with hx|hx
    · obtain ⟨iv,hi,hx⟩ := n.exists_gap_hit (by simp [Band.densityCuts]) (by simp [Band.densityCuts]) hx.1 hx.2 hc hout
      exact ⟨⟨iv,(numbersInterval_mem n).mpr (Or.inl hi)⟩,hx⟩
    · obtain ⟨iv,hi,hx⟩ := n.exists_gap_hit (by simp [Band.densityCuts]) (by simp [Band.densityCuts]) hx.1 hx.2 hc hout
      exact ⟨⟨iv,(numbersInterval_mem n).mpr (Or.inl hi)⟩,hx⟩
noncomputable def intervalNodeValue {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) : ℝ :=
  Band.nodeDensity n.data.e ((iv.val.1+iv.val.2)/2)
 theorem numbersInterval_node_sum {D : ClassDRationalDesign} (n : Numbers D) {x : ℝ}
    (hc : x∉Band.densityCuts n.data n.J) :
    (∑ iv : numbersIntervalSet n,(Ioo iv.val.1 iv.val.2).indicator
      (fun _ => Real.toNNReal (2*intervalNodeValue n iv)) x)=Real.toNNReal (2*Band.nodeDensity n.data.e x) := by
  classical
  have he (iv : numbersIntervalSet n) (hx : x∈Ioo iv.val.1 iv.val.2) : intervalNodeValue n iv=Band.nodeDensity n.data.e x := by
    apply numbersInterval_node_constant n iv ?_ hx
    constructor <;> linarith [hx.1,hx.2]
  by_cases hn : Band.nodeDensity n.data.e x=0
  · rw [hn,mul_zero,Real.toNNReal_zero]
    apply Finset.sum_eq_zero
    intro iv hi
    by_cases hx : x∈Ioo iv.val.1 iv.val.2
    · simp [Set.indicator_of_mem hx,he iv hx,hn]
    · simp [hx]
  · obtain ⟨iv,hiv⟩ := numbersInterval_node_hit n hn hc
    rw [Finset.sum_eq_single iv]
    · simp [Set.indicator_of_mem hiv,he iv hiv]
    · intro j hj hji
      have hh : x∉Ioo j.val.1 j.val.2 := fun hx => hji (numbersInterval_hit_unique n j iv hx hiv)
      simp [hh]
    · simp
 theorem axisMeasure_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ≥0)
    (hf : ∀ i,Measurable (f i)) :
    (∑ i∈s,axisMeasure (f i))=axisMeasure (fun x => ∑ i∈s,f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [axisMeasure]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,ih,←axisMeasure_add (hf i)]
    congr 1
    funext x
    simp [hi]
 theorem intervalNode_measure_partition {D : ClassDRationalDesign} (n : Numbers D) :
    (∑ iv : numbersIntervalSet n,intervalPieceMeasure ⟨2*intervalNodeValue n iv,iv.val.1,iv.val.2⟩)=
      D.nodeMeasure+D.nodeMeasure := by
  classical
  simp_rw [intervalPiece_eq_realDensityMeasure,realDensityMeasure_eq_axis]
  rw [axisMeasure_finset_sum Finset.univ _ (fun i => measurable_const.indicator measurableSet_Ioo)]
  have he : (fun x => ∑ iv : numbersIntervalSet n,(Ioo iv.val.1 iv.val.2).indicator
      (fun _ => Real.toNNReal (2*intervalNodeValue n iv)) x) =ᵐ[volume]
      (fun x => Real.toNNReal (2*Band.nodeDensity n.data.e x)) := by
    filter_upwards [(Band.densityCuts n.data n.J).countable_toSet.ae_notMem volume] with x hx
    exact numbersInterval_node_sum n hx
  have hm : axisMeasure (fun x => ∑ iv : numbersIntervalSet n,(Ioo iv.val.1 iv.val.2).indicator
      (fun _ => Real.toNNReal (2*intervalNodeValue n iv)) x)=
      axisMeasure (fun x => Real.toNNReal (2*Band.nodeDensity n.data.e x)) := by
    unfold axisMeasure
    congr 1
    apply withDensity_congr_ae
    exact he.mono (fun x hx => congrArg (fun q : ℝ≥0 => (q : ENNReal)) hx)
  rw [hm,n.toNumbersAlgebra.nodes]
  change axisMeasure (fun x => Real.toNNReal (2*Band.nodeDensity n.data.e x))=realNodeMeasure n.data.e+realNodeMeasure n.data.e
  rw [realNodeMeasure_eq_axis,←axisMeasure_add (show Measurable (fun x => Real.toNNReal (Band.nodeDensity n.data.e x)) from by
    rw [show (fun x => Real.toNNReal (Band.nodeDensity n.data.e x))=piecesDensity (realNodePieces n.data.e) from funext (fun x => (nodeDensity_eq_pieces _ x).symm)]
    exact piecesDensity_measurable _)]
  congr 1
  funext x
  rw [show 2*Band.nodeDensity n.data.e x=Band.nodeDensity n.data.e x+Band.nodeDensity n.data.e x by ring,
    Real.toNNReal_add (nodeDensity_nonneg _ _) (nodeDensity_nonneg _ _)]
#print axioms intervalNode_measure_partition
end CatalanCore.Uniform.Decay.Machine.LownerSheet



