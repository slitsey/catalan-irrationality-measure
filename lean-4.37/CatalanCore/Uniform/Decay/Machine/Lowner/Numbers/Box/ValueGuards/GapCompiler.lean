module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.GapGeometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.GapWeights
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTableGeometry
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.EndpointCode.FiniteGaps
open Set Band
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class
open NumbersAlgebra.PhaseChain
 theorem between_cell {D : ClassDRationalDesign} (N : Numbers D) (bs : List (ℝ×ℝ))
    (hspan : ∀ iv∈bs,iv.1 ≤ iv.2) (horder : bs.Pairwise (fun iv jv => iv.2 < jv.1))
    (hcuts : Phase.endpoints bs=densityCuts N.data N.J)
    (hbands : ∀ iv∈N.intervals,iv∈bs) (i : Fin (bs.length-1)) {x : ℝ}
    (hx : x∈Ioo (between bs i).1 (between bs i).2) :
    x∈gapCell N.data N.toNumbersAlgebra.certificate N.J (Phase.endpoints (bs.take (i.val+1))) := by
  apply (Phase.ordered_sample_pattern N.toNumbersAlgebra bs hcuts hspan hbands (i := i.val+1) ?_ ?_).1
  · intro iv hi
    exact (Phase.right_le_of_mem_take hspan horder ⟨i.val,by omega⟩ hi).trans_lt hx.1
  · intro iv hi
    exact hx.2.trans_le (Phase.left_le_of_mem_drop hspan horder ⟨i.val+1,by omega⟩ hi)
 def labelIndex (bs : List (ℝ×ℝ)) (i : Fin (bs.length-1)) : Fin (bs.length+1) := ⟨i.val+1,by omega⟩
 def weightCode {s : ℕ} (p : Phase.Plan s) (i : Fin (s+1)) : ℚ :=
  2*p.baselines i-1+(if p.left i then 1 else -1)*(p.labels i : ℚ)/2
 theorem ordered_gap_weight {D : ClassDRationalDesign} (N : Numbers D) (bs : List (ℝ×ℝ))
    (p : Phase.Plan bs.length) (h : Phase.OrderedFacts N.toNumbersAlgebra bs p)
    (hc : p.check=true) (i : Fin (bs.length-1)) :
    N.gapWeight (between bs i)=(weightCode p (labelIndex bs i) : ℝ) := by
  let G := Phase.geometry_of_ordered_cuts N.toNumbersAlgebra h
  let j := labelIndex bs i
  have hwidth := between_order bs h.order i
  have hq : ((between bs i).1+(between bs i).2)/2∈Ioo (between bs i).1 (between bs i).2 := by
    constructor <;> linarith
  have hcell : ((between bs i).1+(between bs i).2)/2∈
      gapCell N.data N.toNumbersAlgebra.certificate N.J (G.gaps j) := by
    exact between_cell N bs (h.span _) h.order h.cut_set h.bands_mem i hq
  have hd := Phase.compile_gaps N.toNumbersAlgebra p G hc j
  exact gap_weight_at_sample N (between bs i) (G.gaps j) (p.labels j) (G.samples j)
    (p.baselines j) (p.left j) hcell (G.sample_mem j) hd (G.baseline j) (G.side j)
 theorem ordered_gaps_permutation {D : ClassDRationalDesign} (N : Numbers D) (bs : List (ℝ×ℝ))
    (p : Phase.Plan bs.length) (h : Phase.OrderedFacts N.toNumbersAlgebra bs p) (hc : p.check=true) :
    N.gaps.Perm (List.ofFn (fun i : Fin (bs.length-1) =>
      (⟨(weightCode p (labelIndex bs i) : ℝ),(between bs i).1,(between bs i).2⟩ : Piece))) := by
  have hkinds : ∀ iv∈bs,iv.1=iv.2 ∨ iv∈N.intervals := by
    intro iv hi
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
    exact (h.cuts i).kind _
  have hp := gap_permutation bs N (h.span _) h.order h.cut_set hkinds h.bands_mem
  have hm := hp.map (fun iv : ℝ×ℝ => (⟨N.gapWeight iv,iv.1,iv.2⟩ : Piece))
  have hw : ∀ i : Fin (bs.length-1),N.gapWeight (between bs i)=(weightCode p (labelIndex bs i) : ℝ) :=
    ordered_gap_weight N bs p h hc
  simpa only [Numbers.gaps,List.map_ofFn,Function.comp_def,hw] using hm
 theorem table_gaps_permutation {D : ClassDRationalDesign} {v : ℕ}
    (T : Phase.Table v) (f : AlgebraicFamily v) (N : Numbers D)
    (lo hi : Fin v→ℚ) {x : Fin v→ℝ} (hx : InBox lo hi x)
    (hm : Phase.Matches f N.toNumbersAlgebra x) (hc : T.check f lo hi=true) :
    N.gaps.Perm (List.ofFn (fun i : Fin ((T.realBlocks f x).length-1) =>
      (⟨(weightCode (T.realPlan f lo hi x) (labelIndex (T.realBlocks f x) i) : ℝ),
        (between (T.realBlocks f x) i).1,(between (T.realBlocks f x) i).2⟩ : Piece))) := by
  apply ordered_gaps_permutation N (T.realBlocks f x) (T.realPlan f lo hi x)
    (T.orderedFacts f N.toNumbersAlgebra lo hi hx hm hc)
  rw [Phase.Table.realPlan,Phase.Plan.reindex_check]
  exact (T.receipts f lo hi hc).plan
#print axioms table_gaps_permutation
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.EndpointCode.FiniteGaps
