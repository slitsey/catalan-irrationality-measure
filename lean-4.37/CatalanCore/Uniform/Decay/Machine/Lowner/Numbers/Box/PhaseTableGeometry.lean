module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseBlock
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseSample
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTableChecks
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
open Band Polynomial SolveAux
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign}

def Plan.reindex {a b : ℕ} (p : Plan a) (h : a=b) : Plan b where
  events i := p.events ⟨i.val,by omega⟩
  labels i := p.labels ⟨i.val,by omega⟩
  baselines i := p.baselines ⟨i.val,by omega⟩
  left i := p.left ⟨i.val,by omega⟩
  taylorBoxes := p.taylorBoxes

theorem Plan.reindex_check {a b : ℕ} (p : Plan a) (h : a=b) : (p.reindex h).check=p.check := by
  subst b
  rfl

@[simp] theorem Table.realBlocks_length {v : ℕ} (T : Table v) (f : AlgebraicFamily v) (x : Fin v→ℝ) :
    (T.realBlocks f x).length=T.blocks.length := by simp [Table.realBlocks,Table.ranges]

def Table.realIndex {v : ℕ} (T : Table v) (f : AlgebraicFamily v) (x : Fin v→ℝ)
    (i : Fin (T.realBlocks f x).length) : Fin T.blocks.length := ⟨i.val,by simpa using i.isLt⟩

def Table.sampleIndex {v : ℕ} (T : Table v) (f : AlgebraicFamily v) (x : Fin v→ℝ)
    (i : Fin ((T.realBlocks f x).length+1)) : Fin (T.blocks.length+1) := ⟨i.val,by simpa using i.isLt⟩

set_option backward.isDefEq.respectTransparency false in
theorem Table.realBlocks_get {v : ℕ} (T : Table v) (f : AlgebraicFamily v) (x : Fin v→ℝ)
    (i : Fin (T.realBlocks f x).length) :
    (T.realBlocks f x).get i=
      (((T.blocks.get (T.realIndex f x i)).range f).1.eval x,
       ((T.blocks.get (T.realIndex f x i)).range f).2.eval x) := by
  unfold Table.realBlocks Table.ranges at i ⊢
  simp only [List.get_eq_getElem,List.getElem_map,Table.realIndex]

noncomputable def Table.realPlan {v : ℕ} (T : Table v) (f : AlgebraicFamily v)
    (lo hi : Fin v→ℚ) (x : Fin v→ℝ) : Plan (T.realBlocks f x).length :=
  (T.plan f lo hi).reindex (T.realBlocks_length f x).symm

theorem Table.band_mem {v : ℕ} (T : Table v) (f : AlgebraicFamily v) (n : NumbersAlgebra D)
    {x : Fin v→ℝ} (hm : Matches f n x) (old : Bool)
    (hb : ∃ b∈T.blocks,b.hasBand old=true) :
    (if old then n.old else n.probe)∈T.realBlocks f x := by
  obtain ⟨b,hb,he⟩ := hb
  cases b with
  | charge => simp [Block.hasBand] at he
  | ordinary => simp [Block.hasBand] at he
  | band old' a up top t rs ns es =>
    have h : old'=old := of_decide_eq_true he
    subst old'
    rw [← band_range_value f n hm old]
    apply List.mem_map.mpr
    exact ⟨(bandLeft f old,bandRight f old),List.mem_map.mpr ⟨.band old a up top t rs ns es,hb,rfl⟩,rfl⟩

noncomputable def Table.orderedFacts {v : ℕ} (T : Table v) (f : AlgebraicFamily v)
    (n : NumbersAlgebra D) (lo hi : Fin v→ℚ) {x : Fin v→ℝ} (hx : InBox lo hi x)
    (hm : Matches f n x) (hc : T.check f lo hi=true) :
    OrderedFacts n (T.realBlocks f x) (T.realPlan f lo hi x) := by
  have h := T.receipts f lo hi hc
  have ho := T.order_sound f lo hi hx h.order
  have he : 1≤ n.data.e := by
    rw [hm.data]
    change (1 : ℝ)≤(f.endpoint : ℝ)
    exact_mod_cast h.endpoint
  refine {
    order := ?_
    cut_set := manifestCheck_sound f n (T.ranges f) hm h.manifest
    bands_mem := ?_
    samples := fun i => ((T.samples (T.sampleIndex f x i)).point : ℝ)
    before := ?_
    after := ?_
    baseline := ?_
    side := ?_
    cuts := ?_
    e_ge_one := he
    taylorCoefficients := (taylorAtOne f.numerator).map (fun a : Scalar v => a.eval x)
    taylor_identity := ?_
    taylor_enclosed := by
      simpa only [Table.realPlan,Plan.reindex,Table.plan] using taylorBoxes_holds f.numerator lo hi hx }
  · apply List.pairwise_iff_get.mpr
    intro i j hij
    rw [T.realBlocks_get f x i,T.realBlocks_get f x j]
    exact ho.1 (T.realIndex f x i) (T.realIndex f x j) hij
  · intro iv hiv
    rw [n.interval_layout] at hiv
    rcases List.mem_append.mp hiv with hiv | hiv
    · by_cases hb : n.oldBand=true
      · have hEq : iv=n.old := by simpa [hb] using hiv
        rw [hEq]
        exact T.band_mem f n hm true (h.old_band (hm.oldBand.symm.trans hb))
      · simp [hb] at hiv
    · by_cases hb : n.openedProbe=true
      · have hEq : iv=n.probe := by simpa [hb] using hiv
        rw [hEq]
        exact T.band_mem f n hm false (h.probe_band (hm.openedProbe.symm.trans hb))
      · simp [hb] at hiv
  · intro i iv hiv
    obtain ⟨j,hj,heq⟩ := List.mem_take_iff_getElem.mp hiv
    have hj' : j<(T.realBlocks f x).length := by omega
    have hjb : j< T.blocks.length := by simpa using hj'
    have hv := ho.2 (T.sampleIndex f x i) ⟨j,hjb⟩
    rw [if_pos (show j<(T.sampleIndex f x i).val by exact Nat.lt_of_lt_of_le (Nat.lt_min.mp hj).1 (by rfl))] at hv
    rw [← heq]
    change ((T.realBlocks f x).get ⟨j,hj'⟩).2<_
    rw [T.realBlocks_get]
    exact hv
  · intro i iv hiv
    obtain ⟨j,hj,heq⟩ := List.mem_drop_iff_getElem.mp hiv
    have hjb : i.val+j< T.blocks.length := by simpa [Nat.add_comm] using hj
    have hv := ho.2 (T.sampleIndex f x i) ⟨i.val+j,hjb⟩
    rw [if_neg (show ¬i.val+j<(T.sampleIndex f x i).val by dsimp [Table.sampleIndex]; omega)] at hv
    rw [← heq]
    change _<((T.realBlocks f x).get ⟨i.val+j,by omega⟩).1
    rw [T.realBlocks_get]
    exact hv
  · intro i
    have hs := (GapSample.check_sound f (T.samples (T.sampleIndex f x i)) lo hi hx h.endpoint
      (h.samples (T.sampleIndex f x i))).1
    simpa only [Table.realPlan,Plan.reindex,Table.plan,Table.sampleIndex,hm.data,AlgebraicFamily.data] using hs
  · intro i
    have hs := (GapSample.check_sound f (T.samples (T.sampleIndex f x i)) lo hi hx h.endpoint
      (h.samples (T.sampleIndex f x i))).2
    change (if (T.samples (T.sampleIndex f x i)).left then (1 : ℝ) else -1)=
      (if ((T.samples (T.sampleIndex f x i)).point : ℝ)<n.J then 1 else -1)
    rw [hm.J]
    exact hs
  · intro i
    rw [T.realBlocks_get]
    exact (T.blocks.get (T.realIndex f x i)).check_sound f n lo hi hx hm
      (h.blocks _ (List.get_mem _ _))
  · rw [hm.data]
    exact (taylorAtOne_polynomial f.numerator x).trans (scalarPolynomial_coefficients _ x)

#print axioms Table.orderedFacts
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase


