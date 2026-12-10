module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPlusOrder
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaRowCertificate

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

noncomputable section

def betaPacketNode (j : Fin 4) : Bool := decide (j = 3)

theorem betaPacketPrefix_order (D : BetaAtomSignature) (b : Fin 4 → ℚ)
    (hb : D.plusOrder = betaPlusOrder b) (n : ℕ) (hn : n ≤ 3) :
    ((univ.filter fun i : Fin 4 => i.val < n).image
      (Sum.inr ∘ betaOrderedPackets b) : Finset BetaFunctional) = betaCovectorPrefix D n := by
  let l := betaPlusOrder b
  have hlen : l.length = 3 := by
    exact (show l.Perm [0,1,2] from List.mergeSort_perm _ _).length_eq
  have hget (i : Fin 3) :
      betaOrderedPackets b i.castSucc = (l[i.val]'(by rw [hlen]; exact i.isLt)).castSucc := by
    rw [betaOrderedPackets_plus]
    change (l[i.val]?.getD 0).castSucc = _
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact i.isLt)]
    rfl
  ext y
  unfold betaCovectorPrefix
  rw [hb, List.mem_toFinset]
  constructor
  · intro hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hlt := (mem_filter.mp hj).2
    let i : Fin 3 := ⟨j.val,hlt.trans_le hn⟩
    have hj : i.castSucc = j := Fin.ext rfl
    let k := l[i.val]'(by rw [hlen]; exact i.isLt)
    have hk : k ∈ l.take n := by
      have ht : i.val < (l.take n).length := by simp [List.length_take,hlen]; omega
      refine List.mem_iff_getElem.mpr ⟨i.val,ht,?_⟩
      rw [List.getElem_take]
    refine List.mem_map.mpr ⟨k,hk,?_⟩
    change Sum.inr k.castSucc = Sum.inr (betaOrderedPackets b j)
    rw [← hj,hget]
  · intro hy
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hk
    have hlt : j < n := by
      rw [List.length_take] at hj
      exact hj.trans_le (min_le_left _ _)
    let i : Fin 3 := ⟨j,hlt.trans_le hn⟩
    refine mem_image.mpr ⟨i.castSucc,mem_filter.mpr ⟨mem_univ _,hlt⟩,?_⟩
    change Sum.inr (betaOrderedPackets b i.castSucc) = Sum.inr k.castSucc
    rw [hget]
    rw [List.getElem_take] at he
    rw [he]

theorem betaPacketPrior_plus (D : BetaAtomSignature) (b : Fin 4 → ℚ)
    (hb : D.plusOrder = betaPlusOrder b) (j : Fin 3) :
    betaPooledPriorLabels (C := BetaModelRow) (betaOrderedPackets b) betaPacketNode j.castSucc =
      betaCovectorPrefix D j.val := by
  unfold betaPooledPriorLabels
  rw [← betaPacketPrefix_order D b hb j.val j.isLt.le]
  congr 1
  ext i
  simp only [mem_filter, mem_univ,true_and]
  constructor
  · exact And.left
  · intro hi
    refine ⟨hi,?_⟩
    have h₁ : i ≠ 3 := by intro h; subst i; have := j.isLt; omega
    have h₂ : j.castSucc ≠ 3 := by
      intro h
      have h' := congrArg (fun t : Fin 4 => t.val) h
      change j.val = 3 at h'
      have := j.isLt
      omega
    simp [betaPacketNode,betaOrderedPackets_node,h₁,h₂]

theorem betaPacketPrior_minus (b : Fin 4 → ℚ) :
    betaPooledPriorLabels (C := BetaModelRow) (betaOrderedPackets b) betaPacketNode 3 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨i,hi,_⟩ := mem_image.mp ha
  obtain ⟨hlt,he⟩ := (mem_filter.mp hi).2
  have hn : i ≠ 3 := hlt.ne
  simp [betaPacketNode,betaOrderedPackets_node,hn] at he

theorem betaPacketPrior_insert (D : BetaAtomSignature) (b : Fin 4 → ℚ)
    (hb : D.plusOrder = betaPlusOrder b) (j : Fin 3) :
    insert (.inr (betaOrderedPackets b j.castSucc))
      (betaPooledPriorLabels (C := BetaModelRow) (betaOrderedPackets b) betaPacketNode j.castSucc) =
      betaCovectorPrefix D (j.val+1) := by
  rw [betaPacketPrior_plus D b hb, ← betaPacketPrefix_order D b hb j.val j.isLt.le,
    ← betaPacketPrefix_order D b hb (j.val+1) j.isLt]
  change insert ((Sum.inr ∘ betaOrderedPackets b) j.castSucc) _ = _
  rw [← Finset.image_insert]
  congr 1
  ext i
  simp only [Finset.mem_insert,mem_filter,mem_univ,true_and]
  constructor
  · rintro (rfl|hi)
    · exact Nat.lt_succ_self _
    · exact hi.trans (Nat.lt_succ_self _)
  · intro hi
    by_cases he : i = j.castSucc
    · exact Or.inl he
    · exact Or.inr (by
        have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
        omega)

end

end CatalanCore.Uniform.Content.Generic.UR
