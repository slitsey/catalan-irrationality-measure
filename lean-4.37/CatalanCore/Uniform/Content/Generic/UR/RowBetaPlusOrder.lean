module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFiniteModel
public import Mathlib.Data.List.Sort

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanMeasure.Parametric

noncomputable section

private theorem betaPlusOrder_perm (b : Fin 4 → ℚ) : (betaPlusOrder b).Perm [0,1,2] :=
  List.mergeSort_perm _ _

def betaPlusAt (b : Fin 4 → ℚ) (i : Fin 3) : Fin 3 :=
  (betaPlusOrder b)[i.val]'(by
    have h : (betaPlusOrder b).Perm [0,1,2] := List.mergeSort_perm _ _
    rw [h.length_eq]
    exact i.isLt)

private theorem betaPlusAt_injective (b : Fin 4 → ℚ) : Function.Injective (betaPlusAt b) := by
  intro i j h
  have nd : (betaPlusOrder b).Nodup := (betaPlusOrder_perm b).nodup_iff.mpr (by decide)
  have hi : i.val < (betaPlusOrder b).length := by rw [(betaPlusOrder_perm b).length_eq]; exact i.isLt
  have hj : j.val < (betaPlusOrder b).length := by rw [(betaPlusOrder_perm b).length_eq]; exact j.isLt
  change (betaPlusOrder b)[i.val] = (betaPlusOrder b)[j.val] at h
  exact Fin.ext (nd.getElem_inj_iff.mp h)

def betaPlusExtend (b : Fin 4 → ℚ) (i : Fin 4) : Fin 4 :=
  if h : i.val < 3 then (betaPlusAt b ⟨i.val,h⟩).castSucc else 3

theorem betaPlusExtend_injective (b : Fin 4 → ℚ) : Function.Injective (betaPlusExtend b) := by
  intro i j h
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;> simp only [betaPlusExtend,hi,hj,dif_pos,dif_neg] at h
  · apply Fin.ext
    have hval : (betaPlusAt b ⟨i.val,hi⟩).val = (betaPlusAt b ⟨j.val,hj⟩).val :=
      congrArg (fun t : Fin 4 => t.val) h
    have he : (⟨i.val,hi⟩ : Fin 3) = ⟨j.val,hj⟩ := betaPlusAt_injective b (Fin.ext hval)
    exact congrArg (fun t : Fin 3 => t.val) he
  · have he := congrArg (fun t : Fin 4 => t.val) h
    have hlt := (betaPlusAt b ⟨i.val,hi⟩).isLt
    change (betaPlusAt b ⟨i.val,hi⟩).val = 3 at he
    omega
  · have he := congrArg (fun t : Fin 4 => t.val) h
    have hlt := (betaPlusAt b ⟨j.val,hj⟩).isLt
    change 3 = (betaPlusAt b ⟨j.val,hj⟩).val at he
    omega
  · apply Fin.ext
    have h₁ := i.isLt
    have h₂ := j.isLt
    omega

/-- The residue packets reordered from smallest to largest allowed
plus degree, followed by the single minus packet. -/
def betaOrderedPackets (b : Fin 4 → ℚ) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (betaPlusExtend b) ⟨betaPlusExtend_injective b,
    Finite.surjective_of_injective (betaPlusExtend_injective b)⟩

theorem betaOrderedPackets_plus (b : Fin 4 → ℚ) (i : Fin 3) :
    betaOrderedPackets b i.castSucc = ((betaPlusOrder b)[i.val]?.getD 0).castSucc := by
  have hi : i.val < (betaPlusOrder b).length := by rw [(betaPlusOrder_perm b).length_eq]; exact i.isLt
  change betaPlusExtend b i.castSucc = _
  simp [betaPlusExtend,betaPlusAt,List.getElem?_eq_getElem hi,i.isLt]

theorem betaOrderedPackets_minus (b : Fin 4 → ℚ) : betaOrderedPackets b 3 = 3 := by
  change betaPlusExtend b 3 = 3
  simp [betaPlusExtend]

theorem betaOrderedPackets_node (b : Fin 4 → ℚ) (i : Fin 4) :
    betaOrderedPackets b i = 3 ↔ i = 3 := by
  constructor
  · intro h
    exact (betaOrderedPackets b).injective (h.trans (betaOrderedPackets_minus b).symm)
  · rintro rfl
    exact betaOrderedPackets_minus b

theorem betaOrderedPackets_sorted (b : Fin 4 → ℚ) {i j : Fin 4}
    (hi : i < j) (hj : j.val < 3) :
    b (betaOrderedPackets b i) ≤ b (betaOrderedPackets b j) := by
  let le := fun i j : Fin 3 => decide (b i.castSucc < b j.castSucc ∨
    (b i.castSucc = b j.castSucc ∧ i ≤ j))
  have ht (x y z : Fin 3) : le x y → le y z → le x z := by
    simp only [le,decide_eq_true_eq]
    intro h₁ h₂
    rcases h₁ with h₁ | ⟨h₁,h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂,h₂'⟩
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inl (h₂ ▸ h₁)
    · exact Or.inl (h₁.symm ▸ h₂)
    · exact Or.inr ⟨h₁.trans h₂,h₁'.trans h₂'⟩
  have htot (x y : Fin 3) : (le x y || le y x) = true := by
    simp only [Bool.or_eq_true,le,decide_eq_true_eq]
    rcases lt_trichotomy (b x.castSucc) (b y.castSucc) with h|h|h
    · exact Or.inl (Or.inl h)
    · rcases le_total x y with ht|ht
      · exact Or.inl (Or.inr ⟨h,ht⟩)
      · exact Or.inr (Or.inr ⟨h.symm,ht⟩)
    · exact Or.inr (Or.inl h)
  have hp := ([0,1,2] : List (Fin 3)).pairwise_mergeSort (le:=le) ht htot
  have hip : i.val < 3 := lt_trans hi hj
  have hii : i.val < (betaPlusOrder b).length := by rw [(betaPlusOrder_perm b).length_eq]; exact hip
  have hjj : j.val < (betaPlusOrder b).length := by rw [(betaPlusOrder_perm b).length_eq]; exact hj
  change (betaPlusOrder b).Pairwise (fun x y => le x y = true) at hp
  have hs := List.pairwise_iff_getElem.mp hp _ _ hii hjj hi
  have h₁ : betaOrderedPackets b i = (betaPlusAt b ⟨i.val,hip⟩).castSucc := by
    change betaPlusExtend b i = _
    simp [betaPlusExtend,hip]
  have h₂ : betaOrderedPackets b j = (betaPlusAt b ⟨j.val,hj⟩).castSucc := by
    change betaPlusExtend b j = _
    simp [betaPlusExtend,hj]
  rw [h₁,h₂]
  simp only [le,decide_eq_true_eq] at hs
  exact hs.elim le_of_lt (fun he => he.1.le)

theorem betaPlusOrder_mem_all (b : Fin 4 → ℚ) (j : Fin 3) : j ∈ betaPlusOrder b := by
  rw [(betaPlusOrder_perm b).mem_iff]
  fin_cases j <;> decide

theorem betaPlusOrder_nondecreasing (b : Fin 4 → ℚ) :
    (betaPlusOrder b).Pairwise (fun i j => b i.castSucc ≤ b j.castSucc) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hb := (betaPlusOrder_perm b).length_eq
  have hi' := hi
  have hj' := hj
  rw [hb] at hi' hj'
  let i₀ : Fin 3 := ⟨i,hi'⟩
  let j₀ : Fin 3 := ⟨j,hj'⟩
  have h := betaOrderedPackets_sorted b (i := i₀.castSucc) (j := j₀.castSucc)
    (show i₀.castSucc < j₀.castSucc from hij) hj'
  rw [betaOrderedPackets_plus,betaOrderedPackets_plus] at h
  simpa only [i₀,j₀,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using h

end

end CatalanCore.Uniform.Content.Generic.UR
